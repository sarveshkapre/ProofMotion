/* Live view. Physical distances use one orthographic scale on all axes.
   Hints, contact marks, the dial and the luminous loci are annotations. */
function arrows(ctx,p,r,ratio,tint,dim=1) {
  const [x,y]=p;
  ctx.save();ctx.globalAlpha=dim;
  for (const d of [-1,1]) {
    const len=clamp(r*.6,5,8),eg=r+clamp(8*ratio,6,11);
    ctx.beginPath();ctx.moveTo(x+d*eg,y-len*.8);ctx.lineTo(x+d*(eg+len*.84),y);
    ctx.lineTo(x+d*eg,y+len*.8);ctx.lineCap="round";ctx.lineJoin="round";
    ctx.lineWidth=1.65;ctx.strokeStyle=tint;ctx.stroke();
  }
  ctx.restore();
}
function drawHint(ctx,P,r,w,h,ray,alpha,collision) {
  if(alpha<.002)return;
  const [x,y]=P, small=w<525, k=clamp(w/840,.78,1.18);
  ctx.save();ctx.globalAlpha=alpha;
  // Always approach the bead from outside the dial, even on narrow phones.
  let side=-1;
  let tx=x+side*(r+74*k), ty=y+(.55*ray);
  if(collision){side=1;tx=x+.84*r+78*k;ty=y+.77*r;}
  tx=clamp(tx,small?41:50,w-(small?41:50));
  ty=clamp(ty,72,h-(w<=600&&h>300?127:101));
  if(!collision&&x<112){tx=Math.max(40,x-38);ty=Math.min(y+ray*.61,h-118);}
  const tx0=tx-side*4*k, ty0=ty-14*k;
  const px=collision?x+.74*r+6:x+(r+6)*.56*side;
  const py=collision?y+.72*r+5:y+(r+7)*.89;
  const controlX=tx0-(collision?-1:side)*.6*k,controlY=collision?py+.42*r:py+22*k;
  ctx.lineWidth=1.22;ctx.strokeStyle=collision?"#f4ddb3":"#b6efec";
  ctx.beginPath();ctx.moveTo(tx0,ty0);ctx.quadraticCurveTo(controlX,controlY,px,py);ctx.stroke();
  let a=Math.atan2(py-controlY,px-controlX);
  ctx.beginPath();ctx.moveTo(px-6*Math.cos(a-.45),py-6*Math.sin(a-.45));
  ctx.lineTo(px,py);ctx.lineTo(px-6*Math.cos(a+.45),py-6*Math.sin(a+.45));ctx.stroke();
  ctx.font="italic "+(small?15:17)+"px Georgia,serif";ctx.textAlign="center";ctx.fillStyle="#f4fbf5";
  ctx.fillText("Drag me",tx,ty);ctx.restore();
}
function stand(ctx,P,r) {
  const [x,y]=P;
  const k=clamp(r*.014,.85,4),b=r*.065;
  ctx.save();ctx.translate(x,y);
  const sh=brassLine(ctx,-b,0,b,0);
  const ht=r*.129;
  ctx.fillStyle=sh;ctx.fillRect(-.35*b,.06*r,b*.7,ht);
  ctx.fillStyle=sh;ctx.fillRect(-b,.187*r,b*2,k*2);
  ctx.fillStyle="#121612";ctx.fillRect(-.67*b,.152*r,b*1.34,k*1.5);
  ctx.fillStyle=sh;ctx.fillRect(-.69*b,.136*r,b*1.38,k*1.48);
  ctx.restore();
}
function raceBase(ctx,cx,cy,s,angle) {
  const u=cy+(1.207+.034*angle)*s;
  const span=s*(1.34-.16*angle);
  const g=stopsOf(ctx.createLinearGradient(cx-span,u,cx+span,u),[
    [0,"#050b0b00"],[.2,"#1a2621cc"],[.5,"#465349"],[.8,"#1c2520d9"],[1,"#050b0b00"]]);
  ctx.save();ctx.fillStyle=g;ctx.beginPath();ctx.ellipse(cx,u,span,(.016+.097*angle)*s,.0,0,TWOPI);ctx.fill();
  let fade=stopsOf(ctx.createLinearGradient(cx-span,u,cx+span,u),[
    [0,"#e2bf7900"],[.25,"#c18c4e72"],[.46,"#ffc675c8"],[.62,"#dfa061b8"],[.85,"#b1885520"],[1,"#33231200"]]);
  ctx.lineWidth=Math.max(1.3,.009*s);ctx.strokeStyle=fade;ctx.stroke();
  cloud(ctx,cx,u+8,span,[0,5,4],.53,.063);
  ctx.restore();
}
function renderCircle(ctx,w,h,model,state,fx) {
  const t=state.t, motion=sampleGuides(model,t),a=fx.angle;
  const compact=w<600 && h>380;
  const top=w<510?55:27, bottom=(compact?118:86)+(compact?18:34)*a, useful=h-top-bottom;
  const radius=Math.max(1,Math.min((w-32)/2.59,useful/2.53,(top+useful*.5-9)/1.405));
  const cx=w*.5,cy=top+useful*.5+radius*.02;
  const az=a*57*D,el=a*12*D,dx=Math.cos(az),dy=Math.sin(az),z=Math.cos(el),v=Math.sin(el);
  const project=([X,Y,Z])=>[cx+radius*(X*dx+Y*dy),cy-radius*((Z-1)*z+v*(Y*dx-X*dy)),(Y*dx-X*dy)*z-Z*v];
  const beadR=radius*model.radius;
  const dialCenter=project([0,.74,1]);
  dial(ctx,dialCenter[0],dialCenter[1],radius,dx,1-.44*a);
  raceBase(ctx,cx,cy,radius,a);
  if(a>.005) {
    ctx.save();ctx.globalAlpha=clamp(a*2);
    for(const q of model.stops)stand(ctx,project(q),radius);
    ctx.restore();
  }
  if(a<.95) {
    ctx.save();ctx.globalAlpha=1-ramp(a*2);
    stand(ctx,[cx,cy+radius],radius);ctx.restore();
  }
  const starts=model.starts.map(project), ends=model.stops.map(project);
  const points=motion.points.map(project);
  const order=[4,3,2,1,0];
  for(const i of order)brassRod(ctx,starts[i][0],starts[i][1],ends[i][0],ends[i][1],radius,i===0);
  if(fx.originalMark && !state.playing && a<.05 && model.offset!==0 && !model.repair) {
    const o=project([-.8,-.56,.4]);
    strokeCircle(ctx,o[0],o[1],beadR,"#f5eac3aa",1);
  }
  const shine=1-ramp(a/.56);
  if(shine>0) {
    const r=motion.gold*radius,b=motion.blue*radius;
    luminousRing(ctx,cx,cy+radius-r,r,dx,honey,shine);
    if(!model.share)luminousRing(ctx,cx,cy+radius-b,b,dx,icy,shine*clamp(Math.abs(r-b)/2,.44,1));
  }
  const us=t-model.silver,ub=t-model.blue;
  const flash=(dt)=>dt>=0?Math.exp(-dt*23):0;
  const atEnd=[flash(ub),flash(us),flash(us),flash(us),flash(us)];
  if(a<.12)cloud(ctx,cx,cy+radius,radius*.33,model.share?honey:icy,.48*flash(Math.max(us,ub)));
  // The bead order is resolved in camera space. Near the finish several
  // disjoint lanes project onto one spot in the front-facing diagram.
  for (const i of order.slice().sort((i,j)=>points[j][2]-points[i][2])) {
    const [x,y]=points[i], glow=atEnd[i];
    if(glow>.03)strokeCircle(ctx,x,y,beadR*(1+2.5*(1-glow)),rgba(i===0?icy:honey,glow*.88),1.5);
    orb(ctx,x,y,beadR,i===0?"blue":"silver",(i===0?.75:.22)+glow*.52);
  }
  const grab=points[0];
  if(!state.playing&&t<.00001){
    const d=fx.active||fx.focused;
    strokeCircle(ctx,...grab.slice(0,2),beadR+(d?5:3.2),d?"#b5fff9":"#90fff0a6",d?1.7:1);
    arrows(ctx,grab,beadR,radius/180,"#a1fff4",d?1:.88);
    if(a<.05 && !d)drawHint(ctx,grab,beadR,w,h,radius,fx.hint,false);
  } else if(fx.focused)strokeCircle(ctx,grab[0],grab[1],beadR+5,"#ccfff9",2);
  return {grab,r:beadR,scale:radius*dx,originX:project([-.8,-.56,.4])[0], motion,project,points,ends};
}
function rule(ctx,X,Y,R,lines,fg) {
  const left=X-R*1.37,right=X+R*1.37;
  const g=stopsOf(ctx.createLinearGradient(left,0,right,0),[[0,rgba(fg,0)],[.2,rgba(fg,.54)],[.5,rgba(fg,.57)],[.8,rgba(fg,.54)],[1,rgba(fg,0)]]);
  segment(ctx,left,Y,right,Y,g,1.2);
  for(let i=-60;i<=60;i++) {
    const x=X+i/50*R;
    const l=R*(i%10===0?.058:i%5===0?.037:.018);
    segment(ctx,x,Y,x,Y+lines*l,rgba(fg,(i%10===0?.72:.46)*clamp((60-Math.abs(i))*.08)),.8);
  }
}
/* A cross-section through the actual two nearest surface points, centered
   at their midpoint. Rotate into the normal to the surfaces. Compute
   the arc drop as x²/(r + sqrt(r²−x²)), including at extreme zoom. */
function contactLens(ctx,w,Y,R,mid,model,a) {
  const r=Math.min(w*.135,R*.57,78), side=model.x>=0?-1:1;
  const X=side===-1?r+w*.055:w-r-w*.055;
  const alternative=sampleContact(model,model.nearest/model.fps).gap;
  const scale=lensScale(R,r,a.gap||alternative);
  const space=a.gap*R*scale;
  const rad=.5*R*scale;
  ctx.save();
  ctx.setLineDash([3,4]);
  segment(ctx,mid+side*10,Y,X-side*r,Y,"#f6fff489",1.2);
  ctx.setLineDash([]);
  strokeCircle(ctx,mid,Y,8.5,"#f4fff7ac",1);
  ctx.translate(X,Y);
  cloud(ctx,0,0,r*1.35,[0,7,10],.98);
  disc(ctx,0,0,r+3,"#08201ffe");
  ctx.save();
  arcPath(ctx,0,0,r);ctx.clip();
  ctx.rotate(Math.atan(a.dx));
  for(const sign of [-1,1]){
    const upper=sign<0;
    const g=stopsOf(ctx.createLinearGradient(0,sign*space*.5,0,sign*r),[
      [0,upper?"#beffff":"#ffe8a7"],[.07,upper?"#59dad9":"#f2be68"],
      [.38,upper?"#237579":"#925328"],[1,upper?"#0b2c37":"#311e18"]]);
    ctx.beginPath();
    for(let i=0;i<=80;i++){
      const u=r*(i/40-1);
      const v=sign*(space*.5+arcDrop(rad,u));
      if(i===0)ctx.moveTo(u,v);else ctx.lineTo(u,v);
    }
    ctx.strokeStyle=upper?"#ddffff":"#fff1c6";ctx.lineWidth=1.3;ctx.stroke();
    ctx.lineTo(r,r*sign);ctx.lineTo(-r,r*sign);ctx.closePath();
    ctx.fillStyle=g;ctx.fill();
  }
  if(!a.atTouch){
    const q=space/2;
    for(const sign of [-1,1]){
      const tip=sign*(q+2);
      segment(ctx,0,tip,0,tip+sign*r*.32,"#eafdfbdc",1);
      for(const d of [-1,1])segment(ctx,0,tip,d*r*.055,tip+sign*.095*r,"#f6fffaff",1.4);
    }
  }else{
    cloud(ctx,0,0,r*.42,[255,251,198],.88);
    disc(ctx,0,0,3.1,"#fffff4");
  }
  ctx.restore();
  strokeCircle(ctx,0,0,r,"#d9fcf7c2",1.15);
  strokeCircle(ctx,0,0,r+3,"#c3e2dd53",1);
  ctx.font="500 "+(r<53?11:12)+"px -apple-system, sans-serif";
  ctx.textAlign="center";ctx.fillStyle="#effffb";
  const label=scale>=1e9?scale/1e9+"B":scale>=1e6?scale/1e6+"M":scale>=1e4?scale/1e3+"k":String(scale);
  ctx.fillText(label+"× zoom",0,r+20);
  ctx.restore();
}
function renderContact(ctx,w,h,model,state,fx) {
  const t=state.t,a=sampleContact(model,t),hz=model.fps,
    K=w<600&&h>380?1:0, top=K?66:42,bottom=K?127:98, available=h-top-bottom,
    R=Math.max(1,Math.min((w-24)/3.44,available/2.59)),r=R/2,X=w/2,Y=top+available/2;
  const y=Y-r,x=X+R*a.x, tx=X+R*model.x,ty=Y+r, markY=y-r-R*.106;
  cloud(ctx,x,y,R*1.22,[13,131,152],.17);
  cloud(ctx,tx,ty,R*1.18,[181,111,30],.14);
  // Camera exposures are uniformly spaced in time and non-uniform in space.
  const upper=[152,232,222];
  rule(ctx,X,markY,R,-1,upper);
  rule(ctx,X,ty+r+.11*R,R,1,[232,179,98]);
  const xAt=(i)=>X+R*(2*(i/hz)**2-1);
  const stride=Math.max(1,Math.ceil(hz/(w<530?18:52)));
  for(let i=0;i<=hz;i+=stride) {
    const xx=xAt(i);
    disc(ctx,xx,markY,2.35,"#091616");
    disc(ctx,xx,markY,i===frameAt(model,t)&&state.frameMode?3.55:1.64,rgba(icy,.89));
  }
  const arrowY=markY+.011*R;
  segment(ctx,x,arrowY,x,y-r,rgba(icy,.52),1.1);
  disc(ctx,x,markY,3.5,"#97fffa");cloud(ctx,x,markY,13,icy,.6);
  const y0=ty+r+R*.11;
  segment(ctx,tx,ty+r,tx,y0,rgba(honey,.66),1);pin(ctx,tx,y0,4);
  ctx.save();ctx.setLineDash([2,5]);
  segment(ctx,tx,markY+8,tx,y0-7,rgba(honey,.48),1.1);
  segment(ctx,X-1.28*R,y,X+1.28*R,y,rgba(icy,.46),1);
  ctx.restore();
  if(model.fps<=12) {
    for(let i=0;i<=hz;i++) {
      const xx=xAt(i);
      if(Math.abs(xx-x)<.03*R)continue;
      const c=i===model.nearest;
      strokeCircle(ctx,xx,y,r,rgba(icy,state.frameMode?(c?.38:.15):(c?.18:.085)),c?1.25:.85);
      disc(ctx,xx,y,1.65,rgba(icy,.64));
    }
  } else {
    ctx.save();ctx.setLineDash([2.5,5]);
    strokeCircle(ctx,X-R,y,r,"#90ece92e");strokeCircle(ctx,X+R,y,r,"#90ece92e");
    ctx.restore();
  }
  const gapAlpha=ramp(1-Math.abs(a.dx)/.64);
  cloud(ctx,tx,ty+r+R*.11,r,honey,.55,.039);
  cloud(ctx,x,markY,r,icy,.32,.045);
  orb(ctx,tx,ty,r,"gold",.34+gapAlpha*.21,true);
  orb(ctx,x,y,r,"blue",.43+gapAlpha*.36,true);
  if(gapAlpha>.02) {
    const halfX=lerp(x,tx,.5);
    cloud(ctx,halfX,Y,r*.64,honey,gapAlpha*.38,.34);
    cloud(ctx,halfX,Y,r*.49,icy,gapAlpha*.19,.31);
    if(a.atTouch) {
      cloud(ctx,halfX,Y,r*1.1,[255,231,160],.93,.039);
      cloud(ctx,halfX,Y,r*.24,[250,250,214],.99);
      disc(ctx,halfX,Y,3.4,"#fffdeb");
    }
  }
  if((!state.playing||state.freeze) && !fx.active && a.gap<.052 && R>=52){
    contactLens(ctx,w,Y,R,(x+tx)/2,model,a);
  }
  if(!state.playing){
    const d=fx.focused||fx.active;
    if(d)strokeCircle(ctx,tx,ty,r+5,"#ffeaba",1.5);
    arrows(ctx,[tx,ty],r,1.35,"#ffdc90",1);
    if(!d)drawHint(ctx,[tx,ty],r,w,h,R,fx.hint,true);
  }
  return {grab:[tx,ty],r,scale:R,originX:X, motion:a,points:[[x,y],[tx,ty]]};
}
class Optics {
  constructor(canvas) {
    this.canvas=canvas;
    this.ctx=canvas.getContext("2d",{alpha:false});
    this.glass=null;
    this.view=null;
    this.metrics=null;
  }
  fit(){
    const r=this.canvas.getBoundingClientRect(),w=r.width,h=r.height;
    const dpr=Math.min(2.5,Math.max(1,window.devicePixelRatio||1),Math.sqrt(5000000/(w*h||1)));
    if(!w||!h)return;
    if(this.metrics&&this.metrics.w===w&&this.metrics.h===h&&this.metrics.dpr===dpr)return;
    this.metrics={w,h,dpr};
    this.canvas.width=Math.round(w*dpr);this.canvas.height=Math.round(h*dpr);
    this.glass=null;
  }
  draw(model,s,fx){
    if(!this.metrics)this.fit();
    if(!this.metrics)return;
    const {w,h,dpr}=this.metrics,ctx=this.ctx;
    if(!this.glass||this.last!==s.experiment){
      this.glass=studio(w,h,dpr,s.experiment===1);this.last=s.experiment;
    }
    ctx.setTransform(1,0,0,1,0,0);
    ctx.drawImage(this.glass,0,0);
    ctx.setTransform(dpr,0,0,dpr,0,0);
    this.view=s.experiment?renderContact(ctx,w,h,model,s,fx):renderCircle(ctx,w,h,model,s,fx);
    return this.view;
  }
}

