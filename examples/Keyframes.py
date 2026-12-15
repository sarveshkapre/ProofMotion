"""Two consecutive 30-fps keys, same heights, different subframe physics.

Run with the Blender command in docs/BLENDER.md after generating drop.solution.json.
This demo constructs and reopens its own scene. It takes no blend input.
"""
import bpy
import sys,json,hashlib
from pathlib import Path
from fractions import Fraction as F
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from tools.fcurve import channels,request
from tools.portable import clear_file_browser_paths
dest=root/'build'
file=dest/'Keyframes.blend'
setup=json.loads((root/'examples/drop.json').read_text())
solution=json.loads((dest/'drop.solution.json').read_text())['ideal']
fps=30

def curve_of(obj):
    return next(c for c in channels(obj) if c.data_path=='location' and c.array_index==2)

def set_up():
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene=bpy.context.scene
    scene.frame_start=1;scene.frame_end=2;scene.render.fps=fps
    scene.unit_settings.system='METRIC'
    scene.name='One frame'
    for i,label in enumerate(('Eased','Physical')):
        bpy.ops.mesh.primitive_uv_sphere_add(segments=56,ring_count=32,radius=.006,location=(-.009+.018*i,0,.8))
        obj=bpy.context.object;obj.name=label
        mat=bpy.data.materials.new(label)
        mat.diffuse_color=((.92,.38,.08,1),(.045,.66,.74,1))[i]
        obj.data.materials.append(mat)
        for f in obj.data.polygons:f.use_smooth=True
        for k,j in [(1,0),(2,3)]:
            obj.location.z=float(F(solution[j][1]))
            obj.keyframe_insert(data_path='location',index=2,frame=k)
        curve=curve_of(obj)
        a,b=curve.keyframe_points
        a.interpolation='BEZIER'
        a.handle_right_type='FREE';b.handle_left_type='FREE'
        a.handle_right=(float(1+fps*F(solution[1][0])),float(F(solution[1][1])))
        b.handle_left=(float(1+fps*F(solution[2][0])),float(F(solution[2 if i else 3][1])))
        curve.update()
    scene.frame_set(1)
    for area in bpy.context.screen.areas:
        if area.type=='VIEW_3D':
            sp=area.spaces.active
            sp.region_3d.view_location=(0,0,.797)
            sp.region_3d.view_distance=.052
            sp.region_3d.view_rotation=(.70710678,.70710678,0,0)
            sp.region_3d.view_perspective='ORTHO'
            sp.clip_start=.0001
            sp.overlay.show_overlays=False
            sp.shading.color_type='MATERIAL'
    bpy.ops.object.select_all(action='DESELECT')
    clear_file_browser_paths()
    bpy.ops.wm.save_as_mainfile(filepath=str(file),compress=True)

def reopen():
    bpy.ops.wm.open_mainfile(filepath=str(file),load_ui=False,use_scripts=False)
    scene=bpy.context.scene
    report={'blender':bpy.app.version_string,'sha256':hashlib.sha256(file.read_bytes()).hexdigest()}
    for name in ['Eased','Physical']:
        obj=bpy.data.objects[name]
        c=curve_of(obj)
        axes={k:setup[k] for k in ['position','velocity','acceleration','tolerance']}
        req=request(c,0,fps=F(scene.render.fps)/F.from_float(scene.render.fps_base),**axes)
        (dest/f'{name.lower()}.json').write_text(json.dumps(req,indent=2)+'\n')
        samples=[]
        for j in range(33):
            scene.frame_set(1+j//32,subframe=(j%32)/32)
            z=obj.evaluated_get(bpy.context.evaluated_depsgraph_get()).matrix_world.translation.z
            t=F(j,32*fps)
            expect=F(setup['position'])+F(setup['velocity'])*t+F(setup['acceleration'])*t*t/2
            samples.append([j,z,z-float(expect)])
        report[name]={'endpoints':[samples[k][1] for k in (0,-1)],'half_frame_error_m':samples[16][2],
                      'max_sampled_error_m':max(abs(k[2]) for k in samples)}
    if report['Eased']['endpoints']!=report['Physical']['endpoints']:
        raise RuntimeError('endpoints differ')
    if abs(report['Eased']['half_frame_error_m'])<.001 or report['Physical']['max_sampled_error_m']>5.e-7:
        raise RuntimeError(report)
    print(json.dumps(report,indent=2))
    (dest/'handles.json').write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    set_up()
    reopen()
