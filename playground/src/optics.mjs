/* Local renderer. An orthographic camera looks at the apparatus.
   All surfaces are procedural. The environment and material samples are
   reused across frames; positions and the projecting circles are live. */
import {clamp,lerp} from './physics.mjs';
const TWOPI=2*Math.PI, D=Math.PI/180;
const icy=[52,238,234], honey=[252,183,73], ivory=[222,241,247];
const rgba=(v,a)=>"rgba("+v.join(",")+","+clamp(a)+")";
const ramp=(x)=>clamp(x)**2*(3-2*clamp(x));
function stopsOf(g,pairs){
  for(const [p,c] of pairs)g.addColorStop(p,c);
  return g;
}
function arcPath(ctx,x,y,r,from=0,to=TWOPI) {
  ctx.beginPath();ctx.arc(x,y,Math.max(.001,r),from,to);
}
function strokeCircle(ctx,x,y,r,color,line=1){
  arcPath(ctx,x,y,r);ctx.strokeStyle=color;ctx.lineWidth=line;ctx.stroke();
}
function disc(ctx,x,y,r,color){
  arcPath(ctx,x,y,r);ctx.fillStyle=color;ctx.fill();
}
function segment(ctx,x,y,X,Y,color,line=1){
  ctx.beginPath();ctx.moveTo(x,y);ctx.lineTo(X,Y);ctx.strokeStyle=color;ctx.lineWidth=line;ctx.stroke();
}
function cloud(ctx,x,y,r,tint,opacity=.5,vRatio=1,rotation=0){
  if(!(r>0&&opacity>0&&vRatio>0))return;
  ctx.save();ctx.translate(x,y);ctx.rotate(rotation);ctx.scale(1,vRatio);
  const g=ctx.createRadialGradient(0,0,0,0,0,r);
  g.addColorStop(0,rgba(tint,opacity));g.addColorStop(.25,rgba(tint,opacity*.65));
  g.addColorStop(.63,rgba(tint,opacity*.2));g.addColorStop(1,rgba(tint,0));
  ctx.fillStyle=g;ctx.fillRect(-r,-r,2*r,2*r);ctx.restore();
}
function seeded(seed) {
  return ()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/4294967296;};
}
function surface(w,h) {
  const c=document.createElement("canvas");
  c.width=Math.max(1,Math.round(w));c.height=Math.max(1,Math.round(h));
  return c;
}
function pinLight(x,y,w,h,soft=.08) {
  const d=Math.max(Math.abs(x)-w,Math.abs(y)-h);
  return 1-ramp((d+soft)/(2*soft));
}
function bell(x){return Math.exp(-x*x);}
/* Evaluate an actual sphere against a rectangular light rig once per material.
   The glass layer bends the transmitted rays at both interfaces. Reflections
   are evaluated separately, with a fifth-order Fresnel falloff. */
const marbleCache=new Map();
function sphereMaterial(name) {
  if(marbleCache.has(name))return marbleCache.get(name);
  const size=name.startsWith("large")?540:148,kind=name.replace("large",""),
    canvas=surface(size,size),ctx=canvas.getContext("2d"),arr=ctx.createImageData(size,size),
    pixels=arr.data, blue=kind==="blue", gold=kind==="gold",sil=!blue&&!gold;
  const alloy=blue?[.105,.82,.86]:gold?[.98,.58,.155]:[.84,.92,.97];
  const cold=[.66,.91,1], warm=[1,.80,.5],glass=blue?[.00,.48,.64]:gold?[.9,.345,.035]:[.29,.45,.53];
  const eta=1/1.48;
  for(let y=0;y<size;y++){
    const ny=1-(2*y+1)/size;
    for(let x=0;x<size;x++){
      const nx=(2*x+1)/size-1,r2=nx*nx+ny*ny;
      if(r2>1)continue;
      const k=4*(y*size+x),nz=Math.sqrt(1-r2),rad=Math.sqrt(r2);
      const rx=2*nz*nx,ry=2*nz*ny,rz=2*nz*nz-1,
        az=Math.atan2(rx,rz),fr=(1-nz)**5;
      const bend=2*(Math.acos(nz)-Math.asin(rad*eta));
      const tx=-Math.sin(bend)*nx/Math.max(1e-9,rad),ty=-Math.sin(bend)*ny/Math.max(1e-9,rad);
      const key=pinLight(az+.68+.09*ry,ry-.66+.04*rx,.43,.184,.035);
      const strip=pinLight(az+1.39+.32*ry,ry-.26,.065,.48,.043);
      const side=pinLight(az-1.68+.38*ry,ry-.11,.11,.47,.044);
      const crown=pinLight(az-.39,ry-.915,.9,.025,.021);
      const kick=bell((az-2.39)/.38)*bell((ry-.45)/.75);
      const bounce=pinLight(az+.13,ry+.74,.47,.07,.068);
      const band=bell((ry+.48+.15*Math.sin(az))/0.085);
      const light=bell((nx+.33)/.125)*bell((ny-.408)/.112);
      const arc=bell((rad-.875)/.053)*ramp((-ny+nx*.17+.4)*1.7);
      const caustic=bell((ty-.58)/.25)*bell((tx+.22)/.5);
      const fill=bell((nx+.45)/.68)*bell((ny-.5)/.7);
      const thinRim=bell((rad-.983)/.0125);
      const caustic2=bell((rad-.756)/.023)*bell((nx-.15)/.56)*ramp(-ny*4);
      const inside=bell((ty-.18+tx*.05)/.048)*bell((tx+.31)/.2);
      const band2=bell((ry-.026)/.034)*bell((az-.42)/1.53);
      const floor=bell((ry+.93)/.17);
      const glow=bell((nx-.26)/.45)*bell((ny+.57)/.35);
      const cap=ramp((ny-.05)*3);
      const lightLine=pinLight(az-2.99,ry+.15,.081,.65,.044)+pinLight(az+3.05,ry-.17,.052,.55,.04);
      for(let j=0;j<3;j++) {
        const tint=alloy[j];
        const top=.5+.45*ry;
        let c=.006+(.036+.28*top*top+.44*fill)*tint*tint;
        c+=((sil?.19:.27)*cap+1.5*caustic+.35*inside+(sil?.4:1.32)*glow+.13)*glass[j]*glass[j];
        c*=1-.68*bell((ry+.22)/.17)*bell(az/2.4);
        c+=.075*floor*warm[j]+band*(.014+.20*tint)*warm[j]+band2*(.05+.12*tint);
        c+=arc*(.28+1.1*tint)*tint+.69*caustic2*tint+.14*kick*tint;
        c+=fr*(.26+1.7*tint)+1.04*thinRim*(.59+tint);
        c+=.82*kick*cold[j]*tint+1.06*bounce*(.015+tint)*tint;
        c+=(.24+.76*tint)*(1.6*crown+1.75*strip*warm[j]+3.1*side*cold[j]+lightLine*1.17);
        c+=key*(1.8+2.8*tint)+light*(3+3.7*tint);
        if(blue&&j===0)c*=.19+.81*(key+light+side+thinRim+fr);
        if(gold&&j===2)c*=.40+.6*(key+light+side+thinRim+fr);
        pixels[k+j]=Math.round(255*Math.pow(clamp((1-Math.exp(-1.55*c))*1.04),.49));
      }
      pixels[k+3]=Math.round(255*clamp((1-rad)*size*.52));
    }
  }
  ctx.putImageData(arr,0,0);marbleCache.set(name,canvas);return canvas;
}
function orb(ctx,x,y,r,kind,glow=0,large=false) {
  const t=kind==="blue"?icy:kind==="gold"?honey:ivory;
  cloud(ctx,x,y+r*.27,1.43*r,[0,7,8],.8,.89);
  if(glow>0)cloud(ctx,x,y,r*2.8,t,glow*(large?.23:.54));
  const texture=sphereMaterial((large?"large":"")+kind);
  ctx.drawImage(texture,x-r,y-r,r*2,r*2);
  strokeCircle(ctx,x,y,r-.32,rgba(t,.76),large?1:.7);
  if(!large) {
    cloud(ctx,x-.32*r,y-.39*r,r*.66,[239,255,255],.6);
    disc(ctx,x-.28*r,y-.34*r,r*.142,"#ffffff");
  }
}
function brassLine(ctx,x0,y0,x1,y1,muted=false){
  const mods=muted?["#34251a","#705131","#31291e","#947347","#31251a","#654c2e"]:
    ["#9a6b3e","#ffdd98","#976339","#f7dc9f","#53412c","#eeb574"];
  return stopsOf(ctx.createLinearGradient(x0,y0,x1,y1),mods.map((c,i)=>[i/5,c]));
}
function brassRod(ctx,x,y,X,Y,r,blue=false) {
  const len=Math.hypot(X-x,Y-y);
  if(len<.001)return;
  ctx.save();ctx.translate(x,y);ctx.rotate(Math.atan2(Y-y,X-x));ctx.lineCap="round";
  const w=Math.max(1.6,r*.0145);
  segment(ctx,-r*.111,1.5,len+r*.07,1.5,"#050e0daa",w+1.8);
  let linear=stopsOf(ctx.createLinearGradient(0,-w/2,0,w/2),[
    [0,"#382812"],[.21,"#c89f61"],[.44,"#f9e6bd"],[.75,"#9e835a"],[1,"#36291b"]]);
  ctx.fillStyle=linear;ctx.fillRect(-r*.095,-w/2,len+r*.191,w);
  const glint=stopsOf(ctx.createLinearGradient(0,0,len,0),[[0,"#ffeca06b"],[.07,"#faf4d2"],[.39,"#fff8df30"],[.6,"#ffffff74"],[.7,"#fff8bf"],[1,"#b2794622"]]);
  segment(ctx,-r*.08,-.24,len+r*.08,-.24,glint,.74);
  function cap(a,extend) {
    ctx.save();ctx.translate(a,0);ctx.scale(extend,1);
    const b=Math.max(2.1,r*.0218),on=blue?"#5af2e9":"#f6ca7c";
    ctx.fillStyle=brassLine(ctx,0,-b,0,b);ctx.fillRect(.064*r,-b,r*.054,b*2);
    ctx.fillStyle="#412b1b";ctx.fillRect(r*.077,-b,r*.006,b*2);
    ctx.fillStyle=on;ctx.fillRect(r*.085,-b,r*.008,b*2);
    ctx.fillStyle=brassLine(ctx,0,-b*1.24,0,b*1.24);ctx.fillRect(r*.113,-b*1.24,r*.014,b*2.48);
    ctx.fillStyle="rgba(255,222,142,.87)";ctx.fillRect(r*.114,-b*1.2,.65,b*2.4);
    ctx.restore();
  }
  cap(0,-1);cap(len,1);ctx.restore();
}
function luminousRing(ctx,x,y,r,aspect,tint,energy=1){
  if(r<.65||energy<=.001||aspect<=.01)return;
  ctx.save();ctx.translate(x,y);ctx.scale(aspect,1);ctx.globalCompositeOperation="lighter";
  const factor=clamp(r/90,.55,1.23);
  for(const [w,a] of [[35,.018],[22,.03],[13,.045],[9,.065],[6,.12],[3.6,.21],[1.82,.56]]){
    strokeCircle(ctx,0,0,r,rgba(tint,a*energy),w*factor);
  }
  strokeCircle(ctx,0,0,r,rgba(tint,.89*energy),1.54);
  strokeCircle(ctx,0,0,r,rgba([253,255,238],.8*energy),.81);
  ctx.restore();
}
function pin(ctx,x,y,r,screw=true){
  disc(ctx,x,y+1.4,r*1.16,"#081212");
  disc(ctx,x,y,r,brassLine(ctx,x-r,y-r,x+r,y+r));
  disc(ctx,x,y,r*.67,"#45382a");disc(ctx,x,y,r*.55,brassLine(ctx,x,y-r*.56,x,y+r*.58));
  if(screw)segment(ctx,x-.43*r,y+.23*r,x+.42*r,y-.23*r,"#271f17",Math.max(.68,r*.179));
}
function dial(ctx,cx,cy,R,sx=1,opacity=1) {
  ctx.save();ctx.translate(cx,cy);ctx.scale(Math.max(.2,sx),1);ctx.globalAlpha=opacity;
  const k=R/200;
  const rim=brassLine(ctx,-.93*R,-R,.75*R,.94*R),
    tarnish=brassLine(ctx,-.22*R,-R,.41*R,.92*R,true);
  strokeCircle(ctx,0,2*k,1.143*R,"rgba(0,5,4,.49)",7*k);
  strokeCircle(ctx,0,0,R*1.143,tarnish,5.6*k);
  strokeCircle(ctx,0,0,R*1.154,rim,1.85*k);
  strokeCircle(ctx,0,0,R*1.132,rim,.98*k);
  strokeCircle(ctx,0,0,R*1.105,tarnish,.74);
  strokeCircle(ctx,0,0,R*1.199,tarnish,1.03);
  strokeCircle(ctx,0,0,R*1.205,rim,.5);
  for(let i=0;i<144;i++){
    const a=TWOPI*i/144,sa=Math.sin(a),ca=Math.cos(a),big=i%6===0,cardinal=i%18===0;
    const end=cardinal?1.045:big?1.057:1.082;
    segment(ctx,sa*R*end,ca*R*end,sa*R*1.101,ca*R*1.101,
      rgba([237,188,112],(big?.8:.49)*(.85+.15*Math.cos(a*4+2))),Math.max(.62,k*(big?1.15:.78)));
    if(i%18===0&&i%36!==0)pin(ctx,sa*R*1.144,ca*R*1.144,Math.max(2.3,3.95*k));
  }
  ctx.restore();
}
function studio(w,h,dpr,collision) {
  const c=surface(w*dpr,h*dpr),ctx=c.getContext("2d");
  const rng=seeded(22132);
  ctx.scale(dpr,dpr);
  const bg=stopsOf(ctx.createLinearGradient(0,0,w*.88,h),[
    [0,"#081818"],[.26,"#0b2425"],[.57,"#102321"],[.86,"#131c19"],[1,"#0c1212"]]);
  ctx.fillStyle=bg;ctx.fillRect(0,0,w,h);
  cloud(ctx,.34*w,.28*h,w*.62,[23,102,99],.57,.76,-.4);
  cloud(ctx,.71*w,.50*h,w*.45,[130,89,41],.32,.87,-.95);
  cloud(ctx,.21*w,.69*h,w*.45,[3,74,83],.46,.95,-.8);
  cloud(ctx,.53*w,.82*h,w*.34,[9,12,14],.38);
  for (let i=0;i<50;i++){
    const x=lerp(.09,.95,rng())*w,l=2+rng()*w*.15;
    cloud(ctx,x,rng()*.43*h,l,x<w*.5?[105,208,180]:[251,191,114],.012+.021*rng(),w/l*.77,.32);
  }
  const v=ctx.createRadialGradient(w*.48,h*.48,0,w*.48,h*.48,Math.max(w,h)*.62);
  stopsOf(v,[[0,"#00000000"],[.54,"#01070931"],[1,"#020708e1"]]);
  ctx.fillStyle=v;ctx.fillRect(0,0,w,h);
  for(let i=0;i<w*h/675;i++){
    const x=rng()*w,y=rng()*h,r=.32+(rng()**3)*1.5;
    const a=.025+.50*(rng()**3);
    const tint=x+(.1-rng()*.2)*w>w*.48?[248,201,129]:[164,244,233];
    if(r>.85){cloud(ctx,x,y,r*3.4,tint,a*.35);cloud(ctx,x,y,r,tint,a*.69);}
    else disc(ctx,x,y,r,rgba(tint,a*.75));
  }
  // A small amount of fixed, spatial dithering softens low-light banding.
  const tile=surface(181,197),tc=tile.getContext("2d"),tex=tc.createImageData(181,197);
  for(let i=0;i<tex.data.length;i+=4){
    let n=rng()>.5?255:0;tex.data[i]=n;tex.data[i+1]=n;tex.data[i+2]=n;tex.data[i+3]=rng()*4;
  }
  tc.putImageData(tex,0,0);ctx.fillStyle=ctx.createPattern(tile,"repeat");ctx.fillRect(0,0,w,h);
  if(collision)cloud(ctx,.5*w,.4*h,.51*w,[18,48,48],.25);
  return c;
}
