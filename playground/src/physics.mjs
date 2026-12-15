/* Deterministic model and clock. Positive distances are to the right.
   A squared event time remains an exact fraction until a display needs seconds. */
export function ratio(s) {
  const [n,d=1]=String(s).split("/");
  return Number(n)/Number(d);
}
export const clamp=(x,min=0,max=1)=>Math.max(min,Math.min(max,x));
export const lerp=(a,b,x)=>a*(1-x)+b*x;
export function circleData(catalog, offset, gravity=0, repair=false) {
  if (!Number.isInteger(offset) || Math.abs(offset)>100 || ![0,1,2].includes(gravity)) throw RangeError("Unsupported setting");
  const [sx,rx,rz,events] = catalog.guides[100+offset];
  const [silverS, blueS, clear] = events[gravity];
  if (!clear) throw Error("Reference configuration failed its clearance checks");
  const g=ratio(catalog.field[gravity]);
  const silver=Math.sqrt(ratio(silverS)), edited=Math.sqrt(ratio(blueS));
  const blue=repair?silver:edited;
  const starts=catalog.start[1].map(([pos])=>pos.map(ratio));
  const stops=catalog.start[1].map(([,p])=>p.map(ratio));
  starts[0]=[ratio(repair?rx:sx),starts[0][1],repair?ratio(rz):0.4];
  const E=starts.map((_,i)=>ratio(!i&&!repair?blueS:silverS));
  return {kind:"circle",offset,gravity,g,repair,starts,stops,E,silverS,blueS:repair?silverS:blueS,share:repair||blueS===silverS,
          original:[ratio(sx),starts[0][1],.4], solved:[ratio(rx),starts[0][1],ratio(rz)],
          correction:Math.hypot(ratio(rx)-ratio(sx),ratio(rz)-0.4),
          radius:ratio(catalog.start[1][0][2]),silver,blue,delta:blue-silver,
          first:Math.min(blue,silver),last:Math.max(blue,silver),duration:Math.max(blue,silver)};
}
export function sampleGuides(data,t) {
  const s=Math.max(0,t)**2;
  const points=data.starts.map((p,i)=>{
    const k=t>=(i?data.silver:data.blue)?1:clamp(s/data.E[i]);
    return p.map((v,j)=>lerp(v,data.stops[i][j],k));
  });
  return {points, gold:t>=data.silver?0:Math.max(0,(data.E[1]-s)*data.g/4),
    blue:t>=data.blue?0:Math.max(0,(data.E[0]-s)*data.g/4),
    stopped: (t>=data.blue?1:0)+(t>=data.silver?4:0)};
}
export function normalized(n,d) {
  let a=Math.abs(n), b=d;
  while (b) {const q=a%b; a=b; b=q;}
  return d===a?String(n/a):String(n/a)+"/"+String(d/a);
}
/* The second experiment always lasts one second. A snap stores the exact
   time j/f, so changing the camera rate never moves the lower sphere. */
export function contactData(catalog,offset,fps,snap=null) {
  const rateIndex=catalog.rates.indexOf(fps);
  if(rateIndex<0 || !Number.isInteger(offset)|| Math.abs(offset)>50) throw RangeError("Unsupported camera");
  const [s,obs]=catalog.targets[offset+50];
  let [before,after,nearest,proposed,proposedX]=obs[rateIndex];
  let x=offset/100, time=Math.sqrt(ratio(s)), exactS=s;
  if(snap) {
    const [j,f]=snap;
    if(!catalog.rates.includes(f)||!Number.isInteger(j)||2*j<f||4*j*j>3*f*f) throw RangeError("Target out of reach");
    x=(2*j*j-f*f)/(f*f);
    time=j/f; exactS=normalized(j*j,f*f);
    before=Math.floor(j*fps/f); after=Math.ceil(j*fps/f); nearest=Math.floor((2*j*fps+f)/(2*f));
    proposed=clamp(nearest,Math.ceil(fps/2),Math.floor(fps*Math.sqrt(.75)));
    proposedX=normalized(2*proposed**2-fps**2,fps**2);
  }
  const caught=before===after;
  if(caught)time=before/fps;
  return {kind:"collision",offset,fps,snap,x,time,exactS,before,after,nearest,proposed,proposedX,
    caught,duration:1,delta:caught?0:nearest/fps-time};
}
export function frameAt(data,t) {
  return clamp(Math.floor(t*data.fps+1e-9),0,data.fps);
}
export function reframe(previous,next,shown,frameMode) {
  if(!frameMode)return shown;
  if(shown===previous.nearest/previous.fps)return next.nearest/next.fps;
  return Math.round(shown*next.fps)/next.fps;
}
export function stepCamera(data,t,dir) {
  const k=t*data.fps, j=dir<0?Math.ceil(k-1e-9)-1:Math.floor(k+1e-9)+1;
  return clamp(j,0,data.fps)/data.fps;
}
export function sampleContact(data,t) {
  const atTouch=t===data.time;
  // d - 1 = dx²/(sqrt(1 + dx²) + 1) avoids cancellation for fast cameras.
  const dx=atTouch?0:2*t*t-1-data.x;
  return {x:atTouch?data.x:2*t*t-1, dx,gap:dx*dx/(Math.hypot(1,dx)+1),atTouch};
}
export function arcDrop(r,x) {
  return x*x/(r+Math.sqrt(Math.max(0,r*r-x*x)));
}
export function lensScale(pixelsPerMeter,lensRadius,gap) {
  if(!gap)return 6;
  const need=lensRadius*.29/(gap*pixelsPerMeter);
  const base=10**Math.floor(Math.log10(need));
  // Floor to a simple 1, 2, 5 series, so both surfaces fit inside the lens.
  return Math.max(1,base*(need/base>=5?5:need/base>=2?2:1));
}
export function clockAdvance(t,ms,speed,duration) {
  return Math.min(duration,t+ms*.001*speed);
}
// Slow continuous playback holds the exact instant once. The camera never
// inserts this extra sample, and 1× playback keeps an uninterrupted clock.
export function advancePlayback(data,state,ms,ts) {
  if(state.freeze>ts)return {t:state.t,freeze:state.freeze};
  if(state.freeze)ms=Math.max(0,ts-state.freeze);
  const t=clockAdvance(state.t,ms,state.speed,data.duration);
  if(data.kind==="collision"&&!state.frameMode&&state.speed<1&&state.t<data.time&&t>=data.time) {
    return {t:data.time,freeze:ts+1250};
  }
  return {t,freeze:0};
}
export function releaseDefault() {
  return {
    experiment:0, offset:-50,gravity:0,repaired:false,
    target:0,rate:4,snap:null,frameMode:false,angled:false,
    t:0,speed:.2,playing:false,muted:true,freeze:0
  };
}
export function solve(c,s) {
  return s.experiment===0?circleData(c,s.offset,s.gravity,s.repaired):
    contactData(c,s.target,s.rate,s.snap);
}
export function chosenFrame(data,time) {
   const j=Math.round(time*data.fps);
   return j>=Math.ceil(data.fps/2) && 4*j*j<=3*data.fps**2 && Math.abs(j/data.fps-time)<1e-10 ? j:data.proposed;
}
export function placeOnFrame(j,f) { return (2*j*j-f*f)/(f*f); }

// A gentle magnetic detent is reserved for pointer drags on the glass.
// The ordinary setting slider always samples the requested centimetre.
export function captureNear(cm,rate,pixelsPerMeter) {
  if(rate>60)return null;
  const x=clamp(cm,-50,50)/100;
  const k=Math.round(rate*Math.sqrt((x+1)*.5));
  if(2*k<rate||4*k*k>3*rate*rate)return null;
  const target=placeOnFrame(k,rate);
  const tolerance=Math.min(.028,4/Math.max(pixelsPerMeter,1),.6/rate,Math.abs(target)*.34);
  return Math.abs(target-x)<=tolerance?[k,rate]:null;
}

export function exactRequest(catalog,state){
  if(state.experiment) {
    return {op:"isolate",a:{position:[-1,1,0],velocity:[0,0,0]},
      b:{position:[state.snap?normalized(2*state.snap[0]**2-state.snap[1]**2,state.snap[1]**2):normalized(state.target,100),0,0],velocity:[0,0,0]},
      field_a:[4,0,0],field_b:[0,0,0],radius_a:"1/2",radius_b:"1/2",duration:1,bits:40};
  }
  const guides=catalog.start[1].map(([start,stop,radius])=>({start:start.slice(),stop,radius}));
  const [sx,rx,rz]=catalog.guides[state.offset+100];
  guides[0].start[0]=state.repaired?rx:sx;
  if(state.repaired)guides[0].start[2]=rz;
  return {op:"guides",scene:{field:[0,0,"-"+catalog.field[state.gravity]],guides}};
}


