const $=id=>document.getElementById(id);
const icon=(id,small="")=>'<svg class="icon '+small+'" aria-hidden="true"><use href="#i-'+id+'"/></svg>';
const setIcon=(id,name)=>$(id).querySelector("use").setAttribute("href","#i-"+name);
const label=(id,s)=>{$(id).setAttribute("aria-label",s);$(id).title=s;};
const press=(id,x)=>$(id).setAttribute("aria-pressed",String(x));
const motionQuery=matchMedia("(prefers-reduced-motion: reduce)");
const titles=["The Broken Circle","The Collision Between Frames"];
const questions=["Five beads, five slopes. Can you get them to the bottom at the same time?",
  "The two balls touch for a single instant. Can you catch it on camera?"];
const worlds=["Earth","Moon","Mars"];
const state=releaseDefault();
const saved=[null,null];
let model=solve(REFERENCE,state);
const stage=new Optics($("picture"));
const fx={active:false,hint:1,angle:0,focused:false,originalMark:false};
let angleRun=null,settle=null,raf=0,prevTick=0,grab=null,inFull=false;
let audio=null,previousFocus=null;
const hideHint=()=>{fx.hint=0;};
const fmt=(x,dec=2)=>Number(x.toFixed(dec)).toString();
const msText=(t,d=2)=>(1000*t).toFixed(d)+" ms";
function durationDiff(dt) {
  if(!dt)return "0 ms";
  const d=Math.abs(dt);
  if(d<.0001)return fmt(d*1e6,2)+" μs";
  return (d*1000).toFixed(2)+" ms";
}
function gapText(d){
  if(d===0)return "Touching";
  if(d<1e-11)return "Under 0.01 nm apart";
  if(d<.000001)return fmt(d*1e9,2)+" nm apart";
  if(d<.0001)return fmt(d*1e6,2)+" μm apart";
  if(d<.01)return fmt(d*1000,3)+" mm apart";
  return fmt(d*100,2)+" cm apart";
}
function offsetText(x,solved=false) {
  if(solved)return "On the circle";
  if(x===0)return state.experiment?"Centered":"On the circle";
  return fmt(Math.abs(x)*100,3)+" cm "+(x<0?"left":"right");
}
function ensureAudio(){
  if(state.muted||!(window.AudioContext||window.webkitAudioContext))return;
  try {
    if(!audio)audio=new (window.AudioContext||window.webkitAudioContext)();
    if(audio.state==="suspended")audio.resume().catch(()=>{});
  } catch(_){audio=null;}
}
function ping(hz,amp=.085,len=.52,when=0){
  if(state.muted||!audio||audio.state!=="running")return;
  const at=audio.currentTime+Math.max(0,when);
  for (const [n,v,l] of [[1,1,1],[2.002,.22,.44],[2.989,.065,.3]]){
    const g=audio.createGain(),o=audio.createOscillator();
    o.frequency.value=hz*n;
    g.gain.setValueAtTime(.00001,at);
    g.gain.exponentialRampToValueAtTime(amp*v,at+.004);
    g.gain.exponentialRampToValueAtTime(.00001,at+len*l);
    o.connect(g);g.connect(audio.destination);o.start(at);o.stop(at+len*l+.02);
  }
}
function primeTones(){
  ensureAudio();
  const sound=audio;
  const chime=()=>{if(audio===sound){ping(587.33,.08,.46);ping(880,.053,.48,.09);}};
  if(sound?.state==="suspended")sound.resume().then(chime).catch(()=>{});else chime();
}
function crossed(old,now){
  if(!state.experiment){
    if(old<model.silver&&now>=model.silver)ping(587.33,.10,.98);
    if(old<model.blue&&now>=model.blue)ping(880,.085,.92);
  }else{
    if(old<model.time&&now>=model.time&&(!state.frameMode||model.caught)) {
      ping(739.99,.095,.65);ping(1108.73,.052,.67,.012);
    }else if(state.frameMode&&model.fps<=12&&frameAt(model,now)!==frameAt(model,old)){
      ping(305,.043,.06);
    }
  }
}
function shownTime() {
  return state.experiment&&state.frameMode?frameAt(model,state.t)/model.fps:state.t;
}
function nowPlot(){
  let data=model;
  const clock=performance.now();
  if(angleRun){
    const u=clamp((clock-angleRun.start)/460);
    fx.angle=lerp(angleRun.from,angleRun.to,ramp(u));
    if(u===1)angleRun=null;
  }
  if(settle){
    const u=clamp((clock-settle.start)/420);
    if(u===1)settle=null;
    else {
      // A setup adjustment at zero time is distinct from running a simulation.
      const a=settle.from,b=settle.to,q=ramp(u),p=a.map((v,i)=>lerp(v,b[i],q));
      data={...model,starts:[p,...model.starts.slice(1)],E:[2*(p[0]**2+p[2]**2)/(model.g*p[2]),...model.E.slice(1)],share:false};
    }
  }
  const t=shownTime(), view=stage.draw(data,{...state,t},fx);
  if(!view)return;
  const target=$("grab");
  const size=Math.max(54,view.r*2+18);
  target.style.cssText="left:"+view.grab[0]+"px;top:"+view.grab[1]+"px;width:"+size+"px;height:"+size+"px";
  const live=$("live");
  const compact=inFull||matchMedia("(max-width:960px)").matches;
  let msg="";
  if(!state.experiment) {
    if(t>=model.last)msg=model.share?"All five together":"Blue "+$("result").textContent;
    else if(t===0&&!state.playing&&!fx.hint&&compact)msg=model.share?"All five together":"Blue "+$("result").textContent;
    else if(t>=model.first)msg= t>=model.silver?"Four down · one to go":"Blue finishes first";
  }else if(state.t>0||state.playing||state.frameMode) {
    const collision=view.motion;
    const prefix=state.frameMode?"Frame "+frameAt(model,t)+"  ·  ":"";
    msg=prefix+gapText(collision.gap)+(state.freeze?" · time frozen":"");
  }else if(compact&&!fx.hint){
    msg=model.caught?"Touch on frame "+model.nearest:"Frame "+model.nearest+" · "+$("result").textContent;
  }
  if(live.hidden!==!msg)live.hidden=!msg;
  if($("liveText").textContent!==msg)$("liveText").textContent=msg;
  $("reveal").hidden=!!(state.experiment||state.playing||state.angled||t<model.first);
  const eventAt=state.experiment ? (state.frameMode ? (frameAt(model,t)===model.nearest?"frame":""):(t===model.time?"touch":"")) :
    (model.share&&t===model.last?"both":t===model.silver?"silver":t===model.blue?"blue":"");
  if($("times").dataset.current!==eventAt)$("times").dataset.current=eventAt;
  const pct=t/model.duration;
  $("seek").value=String(Math.round(pct*1000000));
  $("seek").style.setProperty("--p",(pct*100)+"%");
  $("seek").setAttribute("aria-valuetext",t.toFixed(5)+" seconds"+(state.experiment&&state.frameMode?", frame "+frameAt(model,t):""));
  $("clock").textContent=t.toFixed(3)+" s";
  $("previous").disabled=t<=0;$("following").disabled=t>=model.duration;
  if(state.experiment&&!model.caught){
    const j=chosenFrame(model,t);
    const text="Catch on frame "+j;
    if($("solve").lastElementChild.textContent!==text)$("solve").lastElementChild.textContent=text;
  }
  if(shouldRun())schedule();
}
function shouldRun(){return (state.playing||angleRun||settle)&&!document.hidden;}
function schedule(){if(!raf)raf=requestAnimationFrame(tick);}
function tick(ts){
  raf=0;
  if(state.playing){
    const old=state.t;
    const elapsed=Math.max(0,ts-prevTick);prevTick=Math.max(ts,prevTick);
    const next=advancePlayback(model,state,elapsed,ts);
    state.t=next.t;state.freeze=next.freeze;
    crossed(old,state.t);
    if(state.t>=model.duration){state.playing=false;playButton();}
  }
  nowPlot();
}
function playButton(){
  const done=state.t>=model.duration&&!state.playing;
  const action=state.playing?"Pause":done?"Replay":"Play";
  $("play").lastElementChild.textContent=action;
  $("play").setAttribute("aria-label",action);
  $("play").title=action+" (space)";
  setIcon("play",state.playing?"pause":done?"reset":"play");
}
function halt(){
  state.playing=false;state.freeze=0;prevTick=0;playButton();
}
function play(){
  if(state.playing){
    halt();nowPlot();return;
  }
  ensureAudio();hideHint();settle=null;
  if(state.t>=model.duration-1e-12)state.t=0;
  prevTick=performance.now();state.playing=true;playButton();
  if(state.t===0)ping(330,.038,.13);
  nowPlot();
}
function goTo(t,forceMode){
  halt();settle=null;
  if(state.experiment && forceMode!==undefined) {
    state.frameMode=forceMode;setViews();
  }
  state.t=clamp(t,0,model.duration);
  if(state.experiment&&state.frameMode)state.t=Math.round(state.t*model.fps)/model.fps;
  if(state.t!==0)hideHint();
  playButton();nowPlot();
}
function drawTimeline(){
  let marks="",ticks="";
  if(state.experiment){
    marks='<i class="diamond" style="left:'+(model.time*100)+'%"></i>';
    if(model.fps<=60)ticks="<i></i>".repeat(model.fps+1);
  } else if(!model.share){
    marks='<i class="'+(model.first===model.silver?"warm":"")+'" style="left:'+(100*model.first/model.duration)+'%"></i>';
  }
  $("ticks").innerHTML=ticks;
  $("markers").innerHTML=marks;
}
function setViews(){
  const on=state.experiment?state.frameMode:state.angled;
  press("view0",!on);press("view1",!!on);
  label("view0",state.experiment?"Continuous motion":"Front view");
  label("view1",state.experiment?"Camera frames":"Angled 3D view");
  $("view0").lastElementChild.textContent=state.experiment?"Continuous":"Front";
  $("view1").lastElementChild.textContent=state.experiment?"Frames":"3D";
  setIcon("view0",state.experiment?"wave":"front");
  setIcon("view1",state.experiment?"camera":"3d");
}
function switchView(which){
  if(state.experiment){
    if(state.frameMode===!!which)return;
    // Preserve the comparison when switching back from the nearest camera frame.
    const instant=shownTime();
    if(!which&&instant===model.nearest/model.fps)goTo(model.time,false);
    else if(which&&instant===model.time)goTo(model.nearest/model.fps,true);
    else goTo(instant,!!which);
  }else {
    if(state.angled===!!which)return;
    state.angled=!!which;
    hideHint();
    if(motionQuery.matches){angleRun=null;fx.angle=which;}
    else angleRun={from:fx.angle,to:which,start:performance.now()};
    setViews();nowPlot();
  }
}
function timeChip(name,dot,t,label){
  return '<button type="button" data-when="'+name+'" title="Show '+label+' at '+t+'" aria-label="Show '+label+' at '+t+'"><i class="dot '+dot+'"></i><span>'+label+' <strong>'+t+'</strong></span>'+icon("aim","small")+'</button>';
}
function refreshControl(){
  const c=state.experiment===1;
  const x=c?model.x:state.offset/1000;
  const amount=offsetText(x,!c&&state.repaired);
  const num=c?x*100:state.repaired?(model.solved[0]+.8)*1000:state.offset;
  const limit=c?50:100;
  const pct=50+50*num/limit;
  $("amount").textContent=amount;
  $("shift").min=String(-limit);$("shift").max=String(limit);
  $("shift").step=Number.isInteger(num)?"1":"any";
  $("shift").value=String(num);$("shift").style.setProperty("--p",pct+"%");
  $("shift").setAttribute("aria-valuetext",amount);
  $("grab").setAttribute("aria-valuemin",String(-limit));$("grab").setAttribute("aria-valuemax",String(limit));
  $("grab").setAttribute("aria-valuenow",String(num));$("grab").setAttribute("aria-valuetext",amount);
  $("selectedOption").innerHTML=c?state.rate.toLocaleString("en-US")+" fps":worlds[model.gravity]+'<em>'+model.g.toFixed(2)+' m/s²</em>';
  $("planet").dataset.planet=String(state.gravity);
  $("choose").value=c?String(state.rate):String(state.gravity);
  $("result").classList.toggle("good",c?model.caught:model.share);
  if(!c){
    $("eyeline").textContent=model.repair?fmt(model.correction*100,2)+" cm "+(model.solved[2]>.4?"up":"down")+" the blue rail":model.share?"Finish times match":"Blue bead finishes";
    $("result").textContent=model.share?"All five together":durationDiff(model.delta)+(model.delta<0?" early":" late");
    $("times").innerHTML=timeChip("silver","silver",msText(model.silver),"Silver")+timeChip("blue","blue",msText(model.blue),"Blue");
    $("solve").lastElementChild.textContent=state.repaired?"Undo the fix":model.share?"Break the tie":"Make it a tie";
    setIcon("solve",state.repaired?"reset":model.share?"move":"tie");
  }else{
    $("eyeline").textContent=model.caught?"The camera catches it":"The nearest frame is";
    $("result").textContent=model.caught?"Touch on frame "+model.nearest:durationDiff(model.delta)+(model.delta<0?" early":" late");
    $("times").innerHTML=timeChip("touch","gold",msText(model.time),"Touch")+timeChip("frame","blue",msText(model.nearest/model.fps),"Frame "+model.nearest);
    $("solve").lastElementChild.textContent=model.caught?"Move it between frames":"Catch on frame "+model.proposed;
    setIcon("solve",model.caught?"move":"aim");
  }
  drawTimeline();setViews();playButton();nowPlot();
}
function adjust(n,snap=null){
  const c=state.experiment;
  n=Math.round(c?clamp(n,-50,50):clamp(n,-100,100));
  if(c){state.target=n;state.snap=snap;}
  else{state.offset=n;state.repaired=false;}
  hideHint();settle=null;
  if(!c)state.t=0;
  halt();
  const hit=c?model.caught:model.share;
  model=solve(REFERENCE,state);
  if(!hit&&(c?model.caught:model.share)){
    ensureAudio();ping(587,.064,.42);ping(880,.06,.42,.065);
  }
  refreshControl();
}
function fix(){
  hideHint();ensureAudio();halt();settle=null;
  if(state.experiment){
    if(model.caught){
      state.snap=null;state.target=0;state.frameMode=true;
      model=solve(REFERENCE,state);state.t=model.nearest/model.fps;
    }else {
      const j=chosenFrame(model,shownTime());
      state.snap=[j,state.rate];state.frameMode=true;
      model=solve(REFERENCE,state);state.t=model.time;ping(659,.08,.42);ping(988,.07,.48,.06);
    }
  }else{
    const from=model.starts[0];state.t=0;
    if(!state.repaired&&model.share)state.offset=-50;
    else state.repaired=!state.repaired;
    model=solve(REFERENCE,state);
    if(!motionQuery.matches)settle={from,to:model.starts[0],start:performance.now()};
    if(model.share){ping(587,.074);ping(880,.074,.68,.09);}
  }
  refreshControl();
}
function gravityOrRate(){
  halt();settle=null;hideHint();
  const next=Number($("choose").value);
  if(state.experiment){
    const t=shownTime();
    state.rate=next;
    state.t=reframe(model,solve(REFERENCE,state),t,state.frameMode);
  }else{
    // Changing planets restarts the release clock, preserving the initial geometry.
    state.gravity=next;state.t=0;
  }
  model=solve(REFERENCE,state);refreshControl();
}
function revealStage() {
  const scene=$("stage").getBoundingClientRect();
  if(!inFull&&(scene.top<0||scene.bottom>innerHeight)) {
    $("stage").scrollIntoView({block:"nearest",behavior:motionQuery.matches?"instant":"smooth"});
  }
}
function jump(event) {
  revealStage();
  if(event==="silver"||event==="blue"){
    goTo(model[event]);
    if(!state.angled)switchView(1);
  }else if(event==="touch"){
    goTo(model.time,false);ensureAudio();ping(740,.056);
  }else if(event==="frame"){
    goTo(model.nearest/model.fps,true);
  }
}
function init(which,updateHash=false){
  halt();angleRun=null;settle=null;grab=null;
  if(inFull)toggleZoom();
  const oldSpeed=state.speed, muted=state.muted;
  const restored=saved[which];
  Object.assign(state,releaseDefault(),restored||{},{experiment:which,muted,speed:oldSpeed,freeze:0,playing:false});
  Object.assign(fx,{angle:state.angled?1:0,active:false,hint:restored?0:1,originalMark:false,focused:false});
  const c=state.experiment;
  model=solve(REFERENCE,state);
  $("app").dataset.lab=String(c);
  $("number").textContent="Experiment 0"+(c+1);
  $("title").textContent=titles[c];$("question").textContent=questions[c];
  document.title=titles[c]+" · ProofMotion Playground";
  $("beadDot").classList.toggle("gold",!!c);$("shiftLabel").textContent=c?"Gold ball":"Blue bead";
  $("shift").setAttribute("aria-label",c?"Move the gold ball":"Move the blue bead");
  $("grab").setAttribute("aria-label",c?"Gold ball position":"Blue bead starting position");
  $("selectorLabel").textContent=c?"Frame rate":"Gravity";$("planet").hidden=!!c;
  $("choose").innerHTML=c?REFERENCE.rates.map(n=>'<option value="'+n+'">'+n.toLocaleString("en-US")+' fps</option>').join(""):worlds.map((n,i)=>'<option value="'+i+'">'+n+" · "+ratio(REFERENCE.field[i]).toFixed(2)+' m/s²</option>').join("");
  $("nextLabel").textContent=c?"Previous experiment":"Next experiment";
  $("nextTitle").textContent=titles[1-c];setIcon("nextLab",c?"prev":"next");
  $("previous").hidden=$("following").hidden=!c;
  $("picture").setAttribute("aria-label",c?"A blue sphere moves to the right just above a stationary gold sphere. They touch only when their centers line up vertically.":"A blue bead and four silver beads slide on straight rails toward the bottom of a circle. They sit in separate lanes.");
  $("zero").textContent=c?"Center":"On circle";
  $("zero").title=c?"Center the gold ball":"Place the blue bead at its original spot on the gold circle";
  document.querySelectorAll(".pick").forEach(b=>b.setAttribute("aria-current",String(Number(b.dataset.exp)===c)));
  if(updateHash) {
    const h=c?"#collision":"#circle";
    if(location.hash!==h)location.hash=h;
    window.scrollTo({top:0,behavior:"instant"});$("title").focus({preventScroll:true});
  }
  stage.fit();refreshControl();
}
function changeExperiment(i){
  closePicker();
  if(i!==state.experiment){
    saved[state.experiment]={...state,t:shownTime(),playing:false,freeze:0};
    if($("dialog").open){previousFocus=null;$("dialog").close();}
    init(i,true);
  }else $("experimentMenu").focus();
}
function toggleZoom(){
  inFull=!inFull;
  document.body.classList.toggle("zoom",inFull);
  for(const x of document.querySelectorAll("header,.inspector,footer"))x.inert=inFull;
  press("expand",inFull);setIcon("expand",inFull?"shrink":"open");
  label("expand",inFull?"Exit expanded view (Esc)":"Expand view");
  stage.fit();nowPlot();
}
function grabStart(e) {
  if(e.button!==0||grab||!stage.view)return;
  e.preventDefault();
  $("grab").setPointerCapture(e.pointerId);
  grab={id:e.pointerId,start:e.clientX,last:e.clientX,moved:false,amount:state.experiment?model.x*100:state.repaired?(model.solved[0]+.8)*1000:state.offset,
        scale:stage.view.scale, wasFixed:!!state.repaired};
  halt();angleRun=null;settle=null;fx.angle=state.angled?1:0;
  fx.active=true;hideHint();$("grab").classList.add("dragging");nowPlot();
}
function grabMove(e) {
  if(!grab||e.pointerId!==grab.id)return;
  if(!grab.moved&&Math.abs(e.clientX-grab.start)<1.2)return;
  grab.moved=true;
  const c=state.experiment;
  const px=e.clientX-grab.start;
  let n=grab.amount+px*(c?100:1000)/(grab.scale||1);
  if(!c&&Math.abs(n)<clamp(2400/grab.scale,5,21))n=0;
  if(!c)fx.originalMark=true;
  grab.last=e.clientX;adjust(n,c?captureNear(n,state.rate,grab.scale):null);
}
function grabEnd(e){
  if(!grab||grab.id!==e.pointerId)return;
  const wasClick=!grab.moved;
  grab=null;fx.active=false;fx.originalMark=false;
  $("grab").classList.remove("dragging");
  if($("grab").hasPointerCapture(e.pointerId))$("grab").releasePointerCapture(e.pointerId);
  if(!wasClick&&e.type==="pointerup"&&state.experiment&&model.caught)goTo(model.time,true);
  else if(wasClick&&e.type==="pointerup"&&state.experiment)goTo(model.time,false);
  else if(wasClick&&e.type==="pointerup"&&!state.experiment&&state.t>0)goTo(0);
  else nowPlot();
}
function grabKey(e) {
  const c=state.experiment,limit=c?50:100;
  const position=c?model.x*100:state.repaired?(model.solved[0]+.8)*1000:state.offset;
  const rise=["ArrowRight","ArrowUp","PageUp"].includes(e.key);
  const n=rise?Math.floor(position+1e-9):Math.ceil(position-1e-9),k=e.shiftKey?10:1;
  let v={Home:-limit,End:limit,ArrowLeft:n-k,ArrowUp:n+k,ArrowRight:n+k,ArrowDown:n-k,PageUp:n+10,PageDown:n-10}[e.key];
  if(v===undefined)return;
  e.preventDefault();e.stopPropagation();adjust(v);
}
function previewMenu(){
  document.querySelectorAll(".pick canvas").forEach((c,i)=>{
    const ctx=c.getContext("2d");
    ctx.drawImage(studio(136,94,1,i),0,0);
    if(i){
      orb(ctx,48,27,20,"blue",.6);orb(ctx,74,66,20,"gold",.6);
    }else{
      const m=circleData(REFERENCE,-50);
      for(const p of m.starts)segment(ctx,68+32*p[0],82-32*p[2],68,82,"#ddbb81",.95);
      luminousRing(ctx,68,50,32,1,honey);
      luminousRing(ctx,68,46.7,35.3,1,icy);
      m.starts.forEach(([x,_,z],i)=>orb(ctx,68+32*x,82-32*z,4.3,i?"silver":"blue",.6));
    }
  });
}
function closePicker(focus=false){
  $("picker").hidden=true;$("experimentMenu").setAttribute("aria-expanded","false");if(focus)$("experimentMenu").focus();
}
function openPicker(){
  if(!$("picker").hidden)return closePicker(true);
  halt();nowPlot();
  if(!$("picker").dataset.drawn){previewMenu();$("picker").dataset.drawn="1";}
  $("picker").hidden=false;$("experimentMenu").setAttribute("aria-expanded","true");
}

function download(){
  const a=document.createElement("a");
  const url=URL.createObjectURL(new Blob([JSON.stringify(exactRequest(REFERENCE,state),null,2)+"\n"],{type:"application/json"}));
  a.href=url;a.download=(state.experiment?"collision":"circle")+".json";document.body.append(a);a.click();a.remove();
  setTimeout(()=>URL.revokeObjectURL(url),30000);
}
// Small, clickable explanatory diagrams use the exact same event times
// as the playback controls. Keep the mathematical notation in the disclosure.
function frameStrip(d) {
  const left=d.before-(d.caught?1:0),right=d.after+(d.caught?1:0);
  const point=100*(d.time*d.fps-left)/(right-left);
  const stamp=msText(d.time,3);
  function shot(j){
    return '<button data-go="photo" data-j="'+j+'" title="Show frame '+j+'"><b>Frame '+j+'</b><span>'+msText(j/d.fps,3)+'</span></button>';
  }
  return '<div class="lesson exposure" style="--instant:'+point+'%" role="group" aria-label="Compare frames around the instant of contact">'+
    '<button data-go="touch" class="instant">'+(d.caught?'Frame '+d.nearest:'Touch')+' · '+stamp+'</button>'+
    '<div class="ruler"><i></i></div><div class="exposures">'+shot(left)+shot(right)+'</div></div>';
}
function progressStrip(d) {
  const pct=t=>(100*clamp((d.first/t)**2));
  const bar=(name,n,style)=>{
    const label=n===100?"100%":Math.min(n,99.99).toFixed(2)+"%";
    return '<div class="gauge '+style+'"><span>'+name+'</span><div><i style="width:'+n+'%"></i></div><strong>'+label+'</strong></div>';
  };
  return '<div class="lesson distance"><span>Distance along each rail at '+msText(d.first)+'</span>'+
    bar("Silver",pct(d.silver),"silver")+bar("Blue",pct(d.blue),"blue")+'</div>';
}
function findArticle(kind){
  const d=model;
  if(kind==="proof")return ["Behind the motion","What’s been checked?",
    '<p>ProofMotion uses Lean, a tool for checking mathematical proofs. The model gives precise rules for the motion. Those rules let us test things that happen even <strong>between two frames</strong>.</p>'+
    (state.experiment?
      '<p>The balls each have a radius of 50 cm. The upper ball accelerates horizontally along a straight path, while the lower one stays fixed. Their paths allow exactly one touch, with no overlap. An exact comparison tells us whether the camera sees it.</p><dl><div><dt>Time of touch, squared</dt><dd>'+d.exactS+' s²</dd></div><div><dt>Camera rate</dt><dd>'+d.fps+' fps</dd></div><div><dt>Captured</dt><dd>'+(d.caught?"Frame "+d.nearest:"No")+'</dd></div></dl>':
      '<p>Each bead slides from rest on its own straight rail. Gravity is constant. The beads have no friction or air resistance and stay at the bottom after arrival.</p><dl><div><dt>Silver time, squared</dt><dd>'+d.silverS+' s²</dd></div><div><dt>Blue time, squared</dt><dd class="fine">'+d.blueS+' s²</dd></div><div><dt>Lane spacing</dt><dd>28 cm</dd></div></dl>')+
    '<p class="subtle">This playground uses reference data generated with ProofMotion 0.1.0. Lean checks the mathematical results. The browser draws an approximation and rounds the readouts. The pixels and the playback clock are outside those proofs.</p>'+
    '<details><summary>Check this setup yourself</summary><p>Download the exact starting conditions as a JSON file. With a local build of ProofMotion, use <code>pm.py run</code> on that file to repeat the calculation. The download contains the physical setup. Frame rate and playback speed stay in the playground.</p><button class="solve" id="download">'+icon("download")+'Download setup</button></details>'];
  if(kind==="help")return ["Playground guide","How to play",
    '<p>'+(state.experiment?'<strong>Drag the gold ball.</strong> Frame zero is the first photo. At lower frame rates the ball snaps into alignment as you drag. Tap it to see the touch. Switch to Frames to see the path a camera records.':'<strong>Drag the blue bead</strong> left or right, or use its slider. Press Play. Watch the two circles shrink as the beads fall. Switch to 3D to see the rails from the side.')+'</p>'+
    '<p>'+(state.experiment?'Select <strong>Touch</strong> to see the exact instant. Select the frame time to see the nearest photo. You can also step to a frame in the second half of the motion and move the gold ball there with the catch button.':'Select either finish time to pause at that exact moment. <strong>Make it a tie</strong> finds a new starting point along the blue rail. Changing gravity restarts the experiment.')+'</p>'+
    '<p>At 0.2× speed, one second of motion takes five seconds to watch.'+(state.experiment?' In slow motion the continuous view briefly freezes at the exact touch. Pause close to it to see the gap magnified.':'')+'</p>'+
    '<details><summary>Keyboard shortcuts</summary><dl><div><dt>Play or pause</dt><dd><kbd>Space</kbd></dd></div><div><dt>Reset time</dt><dd><kbd>R</kbd></dd></div><div><dt>Step through time</dt><dd><kbd>←</kbd> <kbd>→</kbd></dd></div><div><dt>Move a focused ball</dt><dd><kbd>←</kbd> <kbd>→</kbd></dd></div><div><dt>Switch view</dt><dd><kbd>V</kbd></dd></div><div><dt>Leave expanded view</dt><dd><kbd>Esc</kbd></dd></div></dl></details>'+
    '<button class="solve" data-go="play">'+icon("play")+'Try it</button><button class="reset-lab" data-go="reset">Restore this experiment</button>'];
  if(state.experiment) {
    const isOriginal=d.x===0;
    return ["Experiment 02",d.caught?"A perfect snapshot":"The instant in the gap",
      '<p>The blue ball brushes the top of the gold ball at <strong>'+msText(d.time,5)+'</strong> and keeps going. At '+d.fps+' fps the camera takes a photo every '+fmt(1000/d.fps,5)+' ms.</p>'+
      frameStrip(d)+
      (d.caught?'<p>Frame '+d.nearest+' lands exactly on the touch. Change the frame rate and see whether it still catches it.</p>':
        '<p>Frame '+d.before+' comes too early. Frame '+d.after+' comes too late. Even the closer one misses by <strong>'+durationDiff(d.delta)+'</strong>.</p>')+
      (isOriginal?'<p>The original touch time, √(1/2) seconds, is irrational. A camera starting at zero with a whole number of frames per second always misses it. Here each photo is an instant. Real shutters gather light over time.</p>':
      '<p>Moving the gold ball changes when the two centers line up. You can line the balls up exactly when the camera takes a photo.</p>')+
      '<details><summary>See the math</summary><p>The blue ball starts 1 m left of center, at rest. It accelerates to the right at 4 m/s². Its horizontal position in metres after <i>t</i> seconds is</p><div class="formula">x = 2t² − 1</div><p>The vertical gap between centers equals the sum of the radii, so the balls touch exactly when their horizontal positions agree. At frame <i>j</i> and camera rate <i>f</i>, put the gold center at 2(<i>j</i>/<i>f</i>)² − 1 metres.</p></details>'+
      '<button class="solve" data-go="touch">'+icon("aim")+'Show the touch</button>'];
  }
  return ["Experiment 01",d.share?"Why they tie":"Why the circle breaks",
    '<p>On the gold circle, longer rails are steeper. The extra acceleration exactly compensates for the extra distance. Each silver bead covers <strong>the same fraction of its rail</strong> in the same time.</p>'+
    (d.share?'<p>The blue bead starts on that circle too. Halfway through the race by time, every bead has traveled just a quarter of the way. They finish together at '+msText(d.silver)+'.</p>':
      '<p>The blue bead starts '+(d.delta>0?"outside":"inside")+' the gold circle. Its own circle is '+(d.delta>0?"larger":"smaller")+', so it arrives <strong>'+durationDiff(d.delta)+(d.delta>0?" later":" earlier")+'</strong>. Moving it '+fmt(100*d.correction,2)+' cm along its rail puts it on the gold circle again.</p>')+
    progressStrip(d)+
    '<p>'+(d.share?'The ring shrinks as the beads slide.':'Both radii decrease by the same amount until the first finish.')+' The stops line up in front view. Switch to 3D to see the separate lanes.</p>'+
    '<details><summary>See the math</summary><p>A bead starts at height <i>h</i> and horizontal distance <i>x</i> from its stop. The radius of the circle passing through both points with its center directly above the stop is</p><div class="formula">R = (x² + h²) / 2h</div><p>For constant gravity <i>g</i>, the time to the bottom is <i>2√(R/g)</i>. At time <i>t</i>, its shrinking circle has radius <i>R − gt²/4</i> until the bead stops.</p></details>'+
    '<button class="solve" data-go="first">'+icon("clock")+'Show the first finish</button>'];
}
function info(kind) {
  closePicker();previousFocus=document.activeElement;
  halt();nowPlot();
  const [tag,title,body]=findArticle(kind);
  $("dialogTag").textContent=tag;
  $("dialogTitle").textContent=title;
  $("dialogBody").innerHTML=body;
  $("dialog").showModal();$("dialog").scrollTop=0;
  $("close").focus({preventScroll:true});
  if($("download"))$("download").onclick=download;
  for(const b of $("dialog").querySelectorAll("[data-go]"))b.onclick=()=>{
    $("dialog").close();
    const target=b.dataset.go;
    if(target==="play"){goTo(0);play();}
    if(target==="reset"){saved[state.experiment]=null;init(state.experiment);}
    if(target==="photo")goTo(+b.dataset.j/model.fps,true);
    if(target==="touch")jump("touch");
    if(target==="first")jump(model.blue<model.silver?"blue":"silver");
    revealStage();
  };
}
function step(dir){
  if(state.experiment)goTo(stepCamera(model,shownTime(),dir),true);
  else goTo(state.t+dir*model.duration/100);
}
function key(e){
  if(e.metaKey||e.ctrlKey||e.altKey||$("dialog").open)return;
  if(e.key==="Escape"){
    if(!$("picker").hidden){closePicker(true);return;}
    if(inFull){toggleZoom();$("expand").focus();}
    return;
  }
  if(!$("picker").hidden){
    if(e.key==="ArrowDown"||e.key==="ArrowUp"){
      e.preventDefault();let picks=[...document.querySelectorAll(".pick")],k=picks.indexOf(e.target);
      picks[k===0?1:0].focus();
    }
    return;
  }
  if(e.target.matches("select,textarea"))return;
  if(e.key===" "&&!e.target.closest("button")){
    if(!e.repeat)play();e.preventDefault();return;
  }
  if(e.code==="KeyR"){goTo(0);return;}
  if(e.code==="KeyV")switchView(Number(!(state.experiment?state.frameMode:state.angled)));
  if(e.target.matches("input"))return;
  if(e.key==="ArrowLeft"||e.key==="ArrowRight"){
    e.preventDefault();step(e.key==="ArrowLeft"?-1:1);
  }
}
$("play").onclick=play;
$("reset").onclick=()=>goTo(0);
$("reveal").onclick=()=>{switchView(1);$("view1").focus({preventScroll:true});};
$("view0").onclick=()=>switchView(0);$("view1").onclick=()=>switchView(1);
$("speed").onchange=e=>{state.speed=Number(e.target.value);if(state.speed===1)state.freeze=0;$("speedText").textContent=state.speed+"×";};
$("seek").oninput=e=>goTo(+e.target.value*model.duration/1000000);
$("seek").onpointerdown=()=>halt();
$("seek").onkeydown=e=>{
  if(["ArrowLeft","ArrowRight","ArrowUp","ArrowDown","PageDown","PageUp"].includes(e.key)){
    e.preventDefault();e.stopPropagation();
    const delta=["ArrowRight","ArrowUp","PageUp"].includes(e.key)?1:-1;
    const n=e.key.startsWith("Page")?10:1;
    if(state.experiment&&state.frameMode)goTo(shownTime()+delta*n/model.fps);
    else goTo(shownTime()+model.duration*delta*n/100);
  }
};
$("shift").oninput=e=>adjust(+e.target.value);
$("shift").onkeydown=grabKey;
$("zero").onclick=()=>adjust(0);
$("choose").onchange=gravityOrRate;
$("solve").onclick=()=>{fix();revealStage();};
$("times").onclick=e=>{let b=e.target.closest("button");if(b)jump(b.dataset.when);};
$("expand").onclick=toggleZoom;
$("sound").onclick=()=>{
  state.muted=!state.muted;setIcon("sound",state.muted?"quiet":"sound");press("sound",!state.muted);
  $("sound").title=state.muted?"Turn sound on":"Turn sound off";
  if(!state.muted)primeTones();else if(audio){audio.close().catch(()=>{});audio=null;}
};
$("why").onclick=()=>info("why");
$("proof").onclick=()=>info("proof");
$("help").onclick=()=>info("help");
$("close").onclick=()=>$("dialog").close();
$("dialog").onclick=e=>{
  if(e.target!==$("dialog"))return;
  const b=e.target.getBoundingClientRect();
  if(e.clientX<b.left||e.clientX>b.right||e.clientY<b.top||e.clientY>b.bottom)$("dialog").close();
};
$("dialog").onclose=()=>{if(previousFocus?.isConnected)previousFocus.focus({preventScroll:true});};
$("experimentMenu").onclick=openPicker;
$("experimentMenu").onkeydown=e=>{
  if(e.key==="ArrowDown"&&$("picker").hidden){e.preventDefault();e.stopPropagation();openPicker();document.querySelector(".pick").focus();}
};
$("nextLab").onclick=()=>changeExperiment(1-state.experiment);
document.querySelectorAll(".pick").forEach(b=>b.onclick=()=>changeExperiment(+b.dataset.exp));
document.addEventListener("pointerdown",e=>{if(!e.target.closest(".exp-select")&&!$("picker").hidden)closePicker();});
document.addEventListener("focusin",e=>{if(!e.target.closest(".exp-select")&&!$("picker").hidden)closePicker();});
$("previous").onclick=()=>step(-1);$("following").onclick=()=>step(1);
$("grab").addEventListener("pointerdown",grabStart);
$("grab").addEventListener("pointermove",grabMove);
for(const ev of ["pointercancel","lostpointercapture","pointerup"])$("grab").addEventListener(ev,grabEnd);
$("grab").addEventListener("keydown",grabKey);
$("grab").addEventListener("focus",()=>{fx.focused=true;nowPlot();});
$("grab").addEventListener("blur",()=>{fx.focused=false;nowPlot();});
document.addEventListener("keydown",key);
document.addEventListener("visibilitychange",()=>{
  if(document.hidden){halt();cancelAnimationFrame(raf);raf=0;}
  else nowPlot();
});
window.addEventListener("hashchange",()=>{
  const lab=location.hash==="#collision"?1:0;if(lab!==state.experiment)changeExperiment(lab);
});
const observer=new ResizeObserver(()=>{stage.fit();nowPlot();});
observer.observe($("stage"));
addEventListener("resize",()=>{stage.fit();nowPlot();});
motionQuery.addEventListener("change",()=>{
  if(motionQuery.matches){angleRun=null;settle=null;fx.angle=state.angled?1:0;nowPlot();}
});
$("speed").value=String(state.speed);
init(location.hash==="#collision"?1:0);

