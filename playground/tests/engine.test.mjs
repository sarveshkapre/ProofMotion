/* Optional round trip. Only run with a trusted, built ProofMotion 0.1.0. */
import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { join } from 'node:path';
import {releaseDefault,exactRequest,solve,ratio} from '../src/physics.mjs';
const c=JSON.parse(readFileSync(new URL('../evidence/catalog.json',import.meta.url)));
const root=process.env.PM_ROOT;
function engine(state){
  const input=JSON.stringify(exactRequest(c,state));
  return JSON.parse(execFileSync('python3',['-IB',join(root,'pm.py'),'run','-'],{input,encoding:'utf8',timeout:60000}));
}
test('ProofMotion reads saved race setups and agrees on exact event times', {skip:!root},()=>{
  for(const gravity of [0,1,2])for(const offset of [-100,-50,0,71,100])for(const repaired of [false,true]){
    const state={...releaseDefault(),gravity,offset,repaired};
    const a=engine(state),m=solve(c,state);
    assert.equal(a.safe,true);
    assert.equal(a.tied,m.share);
    assert.deepEqual(a.events_s,[m.blueS,...Array(4).fill(m.silverS)]);
    assert.equal(a.pairs.length,10);
    assert.ok(a.pairs.every(pair=>pair.clear));
  }
});
test('ProofMotion replays original, offset and exact camera-aligned targets', {skip:!root},()=>{
  for(const [target,snap] of [[0,null],[-49,null],[50,null],[7,[3,4]],[0,[707,1000]],[23,[19,30]]]){
    const state={...releaseDefault(),experiment:1,target,snap};
    const ans=engine(state),m=solve(c,state);
    if(!snap&&!target)assert.deepEqual(ans,c.graze);
    const l=ratio(ans.lower),r=ratio(ans.upper);
    assert.ok(l<=m.time&&m.time<=r&&r-l<=2**-40, JSON.stringify(ans));
  }
});
