import {test} from "node:test";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {circleData,sampleGuides,contactData,sampleContact,clockAdvance,advancePlayback,frameAt,
  reframe,stepCamera,placeOnFrame,chosenFrame,captureNear,releaseDefault,solve,exactRequest,ratio,lensScale,arcDrop} from "../src/physics.mjs";
const c=JSON.parse(readFileSync(new URL("../evidence/catalog.json",import.meta.url)));
const near=(a,b,tol=2e-14)=>assert.ok(Math.abs(a-b)<=tol,String(a)+" differs from "+b);

test("The Broken Circle uses the film's release and retiming",()=>{
  const d=solve(c,releaseDefault());
  assert.deepEqual(d.starts[0],[-.85,-.56,.4]);
  assert.equal(d.silverS,"400/981");
  assert.equal(d.blueS,"1765/3924");
  assert.equal((d.delta*1000).toFixed(2),"32.12");
  assert.deepEqual(d.solved,[-272/353,-.56,128/353]);
  near(d.correction,Math.hypot(.85-272/353,.4-128/353));
  for(let gravity=0;gravity<3;gravity++){
    const fixed=circleData(c,-50,gravity,true);
    assert.deepEqual(fixed.starts[0],d.solved);
    assert.equal(fixed.silver,fixed.blue);
    assert.equal(fixed.duration,Math.sqrt(4/fixed.g));
  }
});

test("Every guide stays on its shrinking ring until caught, across all 1,206 races",()=>{
  for(let offset=-100;offset<=100;offset++)for(let g=0;g<3;g++)for(const repaired of [false,true]){
    const d=circleData(c,offset,g,repaired);
    const tie=offset===0||repaired;
    assert.equal(d.share,tie);
    assert.equal(Math.sign(d.delta),tie?0:-Math.sign(offset));
    assert.deepEqual(sampleGuides(d,0).points,d.starts);
    assert.deepEqual(sampleGuides(d,d.last+100).points,d.stops);
    assert.equal(sampleGuides(d,d.first).stopped,tie?5:d.blue<d.silver?1:4);
    assert.equal(sampleGuides(d,d.last).stopped,5);
    for(const t of [0,d.first*.17,d.first/2,d.first*.989,d.first,(d.first+d.last)/2,d.last]){
      const a=sampleGuides(d,t);
      for(let i=0;i<5;i++){
        const [x,y,z]=a.points[i],r=i?a.gold:a.blue;
        const [x0,y0,z0]=d.starts[i];
        near(y,y0);
        near(x*x+(z-r)**2,r*r);
        const travel=Math.min(1,(d.g*z0/(2*(x0*x0+z0*z0)))*t*t);
        near(x,(1-travel)*x0);
        near(z,(1-travel)*z0);
        if(t===d.first/2&&d.share)near(z/z0,.75);
      }
    }
  }
});

test("The original touch is missed at every rate, including 1,000 fps",()=>{
  for(const f of c.rates)assert.equal(contactData(c,0,f).caught,false);
  const low=contactData(c,0,4),high=contactData(c,0,1000);
  assert.deepEqual([low.before,low.after,low.nearest],[2,3,3]);
  assert.equal((low.delta*1000).toFixed(2),"42.89");
  assert.equal((sampleContact(low,.75).gap*1000).toFixed(3),"7.782");
  assert.equal(high.nearest,707);
  assert.equal((sampleContact(high,.707).gap*1e9).toFixed(1),"45.6");
  assert.equal(sampleContact(low,low.time).atTouch,true);
  assert.equal(sampleContact(low,.707107).atTouch,false);
  assert.ok(sampleContact(low,.707107).gap>0);
});

test("Every recorded observation of the 1,010 target and rate combinations agrees with integer arithmetic",()=>{
  let count=0;
  for(let cm=-50;cm<=50;cm++)for(const f of c.rates){
    const m=contactData(c,cm,f);
    near(m.time**2,(cm+100)/200);
    let found=0;
    for(let j=0;j<=f;j++){
      const a=sampleContact(m,j/f);
      const hit=200*j*j===(100+cm)*f*f;
      assert.equal(a.atTouch,hit);
      assert.equal(a.gap===0,hit);
      assert.ok(a.gap>=0);
      near(a.gap+1,Math.hypot(1,2*(j/f)**2-1-cm/100));
      if(hit)found++;
      count++;
    }
    assert.equal(found,m.caught?1:0);
    const goal=contactData(c,cm,f,[m.proposed,f]);
    assert.equal(goal.x,ratio(m.proposedX));
    assert.ok(goal.caught&&Math.abs(goal.x)<=.5);
    assert.equal(m.caught,m.delta===0);
    assert.ok(Math.abs(m.delta)<=.5/f+1e-14);
  }
  assert.equal(count,c.rates.reduce((n,f)=>n+101*(f+1),0));
});

test("All feasible camera snaps preserve target position through every frame-rate change",()=>{
  for(const rate of c.rates)for(let j=0;j<=rate;j++){
    if(2*j<rate||4*j*j>3*rate*rate)continue;
    const s={...releaseDefault(),experiment:1,snap:[j,rate]};
    const request=exactRequest(c,s);
    for(const f of c.rates){
      const a=solve(c,{...s,rate:f});
      assert.equal(a.x,placeOnFrame(j,rate));
      assert.equal(a.x,ratio(request.b.position[0]));
      assert.equal(a.caught,(j*f)%rate===0);
      assert.equal(a.before,Math.floor(j*f/rate));
      assert.equal(a.after,Math.ceil(j*f/rate));
      assert.equal(a.nearest,Math.floor(j*f/rate+.5));
      assert.equal(a.time,j/rate);near(a.time**2,ratio(a.exactS));
      const h=sampleContact(a,a.nearest/f);
      assert.equal(h.atTouch,a.caught);
      if(!h.atTouch)assert.ok(h.gap>0);
      assert.ok(Math.abs(ratio(a.proposedX))<=.5);
    }
  }
});

test("Lens magnifies actual separations and preserves curvature even at extreme zoom",()=>{
  for(const R of [75,159,240,508])for(const gap of [1e-13,4.56e-8,.000005,.007782,.025]){
    const radius=Math.min(.45*R,78),zoom=lensScale(R,radius,gap);
    assert.ok(zoom>=1);
    assert.ok(gap*R*zoom>.1*radius&&gap*R*zoom<radius*.32);
    const r=R*zoom*.5;
    for(const u of [0,.2*radius,-.9*radius]){
      const dip=arcDrop(r,u);
      near((dip*(2*r-dip)-u*u)/(1+u*u),0);
    }
  }
});
test("Pointer detents and frame stepping work without changing the actual clock",()=>{
  assert.deepEqual(captureNear(12.75,4,200),[3,4]);
  assert.equal(captureNear(16,4,200),null);
  for(const f of c.rates){
    assert.equal(captureNear(0,f,173),null);
    const a=contactData(c,0,f);
    for(let j=0;j<=f;j++){
      assert.equal(frameAt(a,j/f),j);
      assert.equal(stepCamera(a,j/f,-1),Math.max(0,j-1)/f);
      assert.equal(stepCamera(a,j/f,1),Math.min(f,j+1)/f);
      if(2*j>=f&&4*j*j<=3*f*f)assert.equal(chosenFrame(a,j/f),j);
    }
    assert.equal(stepCamera(a,a.time,-1),a.before/f);
    assert.equal(stepCamera(a,a.time,1),a.after/f);
  }
});
test("Switching rate follows the nearest photo or preserves a free observation",()=>{
  const four=contactData(c,0,4),thousand=contactData(c,0,1000);
  assert.equal(reframe(four,thousand,.75,true),.707);
  assert.equal(reframe(four,thousand,.5,true),.5);
  assert.equal(reframe(four,thousand,four.time,false),four.time);
  const caught=contactData(c,0,4,[3,4]);
  assert.equal(reframe(caught,contactData(c,0,1000,[3,4]),.75,true),.75);
});

test("Only slow continuous playback briefly holds the exact touch, once",()=>{
  const d=contactData(c,0,4);
  const s={...releaseDefault(),experiment:1,t:.70};
  const first=advancePlayback(d,s,50,500);
  assert.deepEqual(first,{t:d.time,freeze:1750});
  assert.deepEqual(advancePlayback(d,{...s,...first},50,1000),first);
  const second=advancePlayback(d,{...s,...first},50,1770);
  near(second.t,d.time+.004);assert.equal(second.freeze,0);
  assert.equal(advancePlayback(d,{...s,speed:1},50,500).freeze,0);
  assert.equal(advancePlayback(d,{...s,frameMode:true},50,500).freeze,0);
  assert.equal(clockAdvance(0,5020,.2,1),1);
  assert.equal(advancePlayback(circleData(c,1),releaseDefault(),2000,4000).freeze,0);
});

test("Bad inputs fail and export preserves all exact coordinates",()=>{
  assert.throws(()=>circleData(c,.1,0),RangeError);
  assert.throws(()=>circleData(c,0,3),RangeError);
  assert.throws(()=>contactData(c,51,4),RangeError);
  assert.throws(()=>contactData(c,0,13),RangeError);
  assert.throws(()=>contactData(c,0,4,[1,4]),RangeError);
  assert.throws(()=>contactData(c,0,4,[4,4]),RangeError);
  assert.throws(()=>contactData(c,0,4,[2.5,4]),RangeError);
  const damaged=structuredClone(c);
  damaged.guides[50][3][0][2]=false;
  assert.throws(()=>circleData(damaged,-50),/clearance/);
  const d=exactRequest(c,{...releaseDefault(),repaired:true,gravity:1});
  assert.deepEqual(d.scene.field,[0,0,"-81/50"]);
  assert.deepEqual(d.scene.guides[0].start,["-272/353","-14/25","128/353"]);
  assert.equal(c.start[1][0][0][0],"-4/5");
});
