"""Reopen the stage in a second Blender process. Drive picture and score from evaluation."""
import sys,math,json,bpy
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0,str(Path(__file__).resolve().parent))
from score import *
from bl_ext.user_default import proofmotion as pm

data=[]
requests=[]
err=bound=0
folder=Path("build")
folder.mkdir(exist_ok=True)
for k,(name,acc,first) in enumerate(TAKES):
    s=bpy.data.scenes[name]
    bpy.context.window.scene=s
    assert s.render.fps==FPS and s.render.fps_base==1 and abs(s.gravity.z+acc)<1e-6
    balls=sorted((o for o in s.objects if 'note_index' in o),key=lambda o:o['note_index'])
    assert len(balls)==12
    keys=[]
    for i,o in enumerate(balls):
        d=part(k,i)
        assert (d['start'],d['end'])==(o.pm_flight.start,o.pm_flight.end)
        channels=pm.inspect(o,s)
        assert pm.report_for(channels)[1]
        requests.extend(channels)
        bound=max(bound,max(pm.assess(c)[1] for c in channels))
        law=pm.plan(o,s)[0]
        keys.append(dict(d,velocity=float(law[1][2]),height=float(law[0][2]),
                         gravity=float(law[2][2]),samples=[],hit=None))
    # Read evaluated world coordinates even during pre-release and hold.
    for frame in range(s.frame_end+1):
        s.frame_set(frame)
        for o,d in zip(balls,keys):
            x,y,z=o.matrix_world.translation
            assert abs(x-d['x'])<1e-6 and abs(y-d['y'])<1e-6
            time=(max(d['start'],min(d['end'],frame))-d['start'])/FPS
            dz=z-(d['height']+d['velocity']*time+d['gravity']*time*time/2)
            err=max(err,abs(dz))
            assert z>=d['z']-1e-5
            if d['hit'] is None and z<=d['z']+1e-5:
                d['hit']=frame
            d['samples'].append(z)
    for i,d in enumerate(keys):
        assert d['hit']==d['end']
        assert (d['hit']==d['beat'])==(k!=1)
        if k:
            assert abs(data[0][i]['height']-d['height'])<5e-7
            assert data[0][i]['start']==d['start']
    data.append(keys)
    print(name,[d['hit']-d['beat'] for d in keys])
print('Max measured sample error',err,'max analytic bound',float(bound))
assert err<1e-5
(folder/'curves.json').write_text(json.dumps(requests,indent=2)+'\n')
(folder/'tape.json').write_text(json.dumps(data)+'\n')
(folder/'measured.json').write_text(json.dumps(dict(max_sample_error_m=err,
    frames=sum(len(d['samples']) for take in data for d in take),
    max_span_bound_m=float(bound),contacts=[[d['hit'] for d in take] for take in data]),indent=2)+'\n')
