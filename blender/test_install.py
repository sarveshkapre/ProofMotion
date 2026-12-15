"""Run in a disposable Blender profile, with the ZIP installed and enabled."""
import bpy, json, tempfile
from pathlib import Path
from bl_ext.user_default import proofmotion as pm

def done(ret):
    assert ret=={'FINISHED'},ret

def rejected(ret):
    assert ret=={'CANCELLED'},ret

op=bpy.ops.proofmotion
s=bpy.context.scene
s.render.fps=30
s.render.fps_base=1.001
o=bpy.context.object
o.keyframe_insert('location',frame=1)
o.location.x=4
o.keyframe_insert('location',frame=31)
old=o.animation_data.action.name
s.frame_set(1)
done(op.start())
f=o.pm_flight
f.end=31
f.goal=(2,3,-1)
done(op.apply())
s.frame_set(31)
assert tuple(o.location)==tuple(f.goal)
assert pm.report_for(pm.inspect(o,s))[1]
done(op.field(strength=1.62))
assert abs(s.gravity.z+1.62)<1e-6
assert not pm.report_for(pm.inspect(o,s))[1]
done(op.apply())
assert pm.report_for(pm.inspect(o,s))[1]
f.pin_v=True
rejected(op.apply())
f.pin_p=False
done(op.apply())
assert pm.report_for(pm.inspect(o,s))[1]
f.pin_v=False
rejected(op.apply())
f.pin_v=True
f.end=1
rejected(op.apply())
f.end=31
with tempfile.TemporaryDirectory() as td:
    name=str(Path(td)/'roundtrip.blend')
    done(bpy.ops.wm.save_as_mainfile(filepath=name))
    done(bpy.ops.wm.open_mainfile(filepath=name))
    s=bpy.context.scene
    o=bpy.context.object
    assert pm.report_for(pm.inspect(o,s))[1]
    file=Path(td)/'curve.json'
    done(op.export(filepath=str(file)))
    assert json.loads(file.read_text())==pm.inspect(o,s)
    curve=o.animation_data.action.layers[0].strips[0].channelbags[0].fcurves[2]
    curve.keyframe_points[0].handle_right.y+=1
    assert pm.assess(pm.inspect(o,s)[2])[0]=='violated'
    curve.mute=True
    try:
        pm.inspect(o,s)
        raise AssertionError("Muted curve")
    except ValueError:
        pass
    done(op.restore())
    assert o.animation_data.action.name==old
    s.frame_set(31)
    assert abs(o.location.x-4)<1e-6
    s.frame_set(1)
    done(op.demo())
    ball=bpy.context.object
    loc=tuple(ball.location)
    done(op.apply())
    ball.pm_flight.target.location.x+=1
    assert not pm.report_for(pm.inspect(ball,s))[1]
    done(op.apply())
    done(op.restore())
    assert not ball.animation_data.action and tuple(ball.location)==loc
    ball.pm_flight.target=ball
    rejected(op.apply())
    ball.pm_flight.target=None
    ball.parent=o
    rejected(op.apply())
    ball.parent=None
    s.unit_settings.scale_length=.1
    rejected(op.apply())
    s.unit_settings.scale_length=1
    s.use_gravity=False
    done(op.apply())
    assert pm.report_for(pm.inspect(ball,s))[1]
print("ProofMotion extension round trip passed")
