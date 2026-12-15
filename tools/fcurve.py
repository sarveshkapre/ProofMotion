"""Export one unmodified Blender 5.3 Bézier channel span as exact JSON.

Works in Blender's Python environment, without importing a theorem prover.
All times are relative seconds. Position units are metres if Blender units
are metres. The caller selects the coordinate and physical reference frame.
"""
from fractions import Fraction as F

def as_rational(x):
    if type(x) is float:
        return F.from_float(x)
    return F(x)

def request(curve,index,*,fps,position,velocity,acceleration,tolerance):
    keys=curve.keyframe_points
    if len(curve.modifiers) or curve.mute or len(curve.sampled_points):
        raise ValueError('only active unmodified curves are supported')
    if not 0<=index<len(keys)-1:
        raise ValueError('missing key pair')
    a,b=keys[index],keys[index+1]
    if a.interpolation!='BEZIER':
        raise ValueError('the outgoing interpolation must be BEZIER')
    origin=as_rational(a.co[0]);rate=as_rational(fps)
    if rate<=0:
        raise ValueError('fps must be positive')
    ctrl=[[(as_rational(point[0])-origin)/rate,as_rational(point[1])]
          for point in (a.co,a.handle_right,b.handle_left,b.co)]
    if not (0<=ctrl[1][0]<=ctrl[2][0]<=ctrl[3][0] and ctrl[3][0]>0):
        raise ValueError('cannot treat crossing or extrapolated time handles as an unmodified cubic')
    return dict(op='curve',position=str(as_rational(position)),velocity=str(as_rational(velocity)),
                acceleration=str(as_rational(acceleration)),tolerance=str(as_rational(tolerance)),
                duration=str(ctrl[3][0]),controls=[list(map(str,z)) for z in ctrl])

def channels(obj):
    """Yield the single-slot object's active curves. Layer mixing is unsupported."""
    anim=obj.animation_data
    if not anim or not anim.action or anim.drivers or anim.nla_tracks:
        raise ValueError('requires one action with no drivers or NLA')
    if obj.parent or obj.constraints:
        raise ValueError('choose an unparented unconstrained object')
    action=anim.action
    if len(action.slots)!=1 or len(action.layers)!=1 or len(action.layers[0].strips)!=1:
        raise ValueError('layered or multiple-slot actions are not supported')
    bags=action.layers[0].strips[0].channelbags
    if len(bags)!=1:
        raise ValueError('expected a single channel bag')
    yield from bags[0].fcurves
