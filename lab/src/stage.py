"""Blender 5.3 authoring for Hang Time. The first pass reads the artist's keys only.

    bash src/blender.sh before
    bash src/blender.sh compare   # after analysis writes build/repair.json
    bash src/blender.sh replay    # reopens both locally generated files

No scene scripts are embedded or accepted. All action data is re-read from disk.
"""
from pathlib import Path
from fractions import Fraction as F
from mathutils import Vector
import hashlib,json,math,struct,sys
import bpy

ROOT=Path(__file__).resolve().parents[1]
D=ROOT/'build'
D.mkdir(exist_ok=True)
sys.path.insert(0,str(ROOT.parent))
from tools.fcurve import channels,request
from tools.portable import clear_file_browser_paths

TAKE=json.loads((ROOT/'takes/drop/animation.json').read_text())
FPS=TAKE['fps']
RATE=2400
SPAN=F(str(TAKE['keys_frame_height'][-1][0]-1))/FPS
FRAMES=int(SPAN*RATE)+1
NAMES=['Original','ProofMotion']
def dump(path,x):
    path.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()

def mat(name,rgb,metal=.0,rough=.35,clear=.0,emit=0):
    m=bpy.data.materials.new(name)
    m.diffuse_color=(*rgb,1)
    if m.node_tree is None:m.use_nodes=True
    bs=m.node_tree.nodes.get('Principled BSDF')
    for slot,value in [('Base Color',(*rgb,1)),('Metallic',metal),('Roughness',rough),
                       ('Coat Weight',clear),('Coat Roughness',.13),('Emission Color',(*rgb,1)),('Emission Strength',emit)]:
        bs.inputs[slot].default_value=value
    return m

def finish(name,m,bevel=.0,smooth=False):
    ob=bpy.context.object
    ob.name=name
    ob.data.materials.append(m)
    if smooth:
        for p in ob.data.polygons:p.use_smooth=True
    if bevel:
        f=ob.modifiers.new('Soft edge','BEVEL');f.width=bevel;f.segments=4;f.harden_normals=True
    return ob

def cube(name,pos,dims,m,bevel=0):
    bpy.ops.mesh.primitive_cube_add(size=1,location=pos)
    ob=bpy.context.object
    ob.dimensions=dims;bpy.ops.object.transform_apply(location=False,rotation=False,scale=True)
    return finish(name,m,bevel)

def drum(name,x,r,lo,hi,m,bevel=0):
    bpy.ops.mesh.primitive_cylinder_add(vertices=192,radius=r,depth=hi-lo,location=(x,0,(lo+hi)/2))
    return finish(name,m,bevel,True)

def lamp(pos,target,size,color,power):
    bpy.ops.object.light_add(type='AREA',location=pos)
    ob=bpy.context.object
    ob.rotation_euler=(Vector(target)-Vector(pos)).to_track_quat('-Z','Y').to_euler()
    ob.data.energy=power;ob.data.color=color;ob.data.shape='RECTANGLE'
    ob.data.size=size[0];ob.data.size_y=size[1]

def view(x,width):
    s=bpy.context.scene
    c=s.camera
    c.location=(x,-9.,2.74)
    c.rotation_euler=(Vector((x,0,1.14))-c.location).to_track_quat('-Z','Y').to_euler()
    c.data.type='ORTHO';c.data.ortho_scale=width
    s.render.resolution_x=2160 if width < 4 else 3840
    s.render.resolution_y=2160;s.render.resolution_percentage=100
    for area in bpy.context.screen.areas:
        if area.type=='VIEW_3D':
            space=area.spaces.active
            space.region_3d.view_perspective='CAMERA'
            space.overlay.show_overlays=False
            space.clip_start=.001
            space.shading.color_type='MATERIAL'
            space.shading.show_cavity=True
    bpy.ops.object.select_all(action='DESELECT')

def pedestal(x,suffix):
    mats=bpy.data.materials
    gold,copper,lacquer,dark,light=[mats[k] for k in ('Pale brass','Shadow bronze','Blue enamel','Carbon','Filament')]
    drum(suffix+' • drum',x,.563,-.42,-.068,lacquer,.021)
    drum(suffix+' • shoulder',x,.603,-.16,-.048,copper,.017)
    drum(suffix+' • lip',x,.615,-.068,-.021,gold,.007)
    drum(suffix+' • isolate',x,.595,-.023,-.008,dark,.002)
    drum(suffix+' • strike face',x,.576,-.012,0,gold,.003)
    for h in [-.105,-.185,-.212]:
        drum('Inlay',x,.604 if h>-.16 else .566,h-.005,h+.005,gold,.002)
    for j in range(5):
        bpy.ops.mesh.primitive_torus_add(major_segments=160,minor_segments=8,
            major_radius=.44+j*.027,minor_radius=.002,location=(x,0,-.00065))
        finish('Lathe line',dark,0,True)
    for side in (-1,1):
        xx=x+side*.82
        cube('Spine',(xx,.75,1.1),(.018,.035,3.45),copper,.006)
        for k in range(26):
            width=.071 if k%5==0 else .025
            cube('Scale',(xx-side*(.01+width/2),.728,.16+.1*k),(width,.014,.006),gold,.0013)
        cube('Strip',(x+side*1.05,.9,1.12),(.015,.019,3.5),light,.005)

def author():
    bpy.ops.wm.read_factory_settings(use_empty=True)
    s=bpy.context.scene
    s.name='Hang Time  •  Original'
    s.frame_start=1;s.frame_end=math.ceil(float(SPAN)*FPS+1)
    s.render.fps=FPS;s.unit_settings.system='METRIC'
    s.world=bpy.data.worlds.new('Atelier')
    s.world.color=(.011,.018,.029)
    s.render.engine='CYCLES';s.cycles.samples=48;s.cycles.use_denoising=True
    mat('Pale brass',(.8,.49,.18),.89,.265)
    mat('Shadow bronze',(.26,.115,.046),.92,.3)
    mat('Blue enamel',(.015,.09,.09),.64,.194,.3)
    mat('Carbon',(.012,.016,.02),.55)
    mat('Filament',(1,.56,.2),0,.3,0,4.0)
    glass=mat('Petrol glass',(.012,.071,.081),.53,.34,.17)
    ball=mat('Vermilion lacquer',(.92,.069,.012),.2,.19,.48)
    cube('Wall',(0,1.28,1.),(7,.14,4.7),glass,.04)
    for i in range(-52,53):
        cube('Flute',(i*.06,1.204,1.),(.036,.048,4.68),glass,.016)
    pedestal(0,'A')
    bpy.ops.mesh.primitive_uv_sphere_add(segments=128,ring_count=64,radius=.16,location=(0,0,0))
    b=finish(NAMES[0],ball,0,True)
    for frame,z in TAKE['keys_frame_height']:
        b.location.z=float(z)
        b.keyframe_insert(data_path='location',index=2,frame=frame)
    # Retain Blender's factory interpolation and handles exactly as inserted.
    for f,label in [(1,'Release'),(17,'Half of the fall time'),(33,'First impact'),(57,'Apex II'),
                    (81,'Second impact'),(99,'Apex III'),(117,'Third impact')]:
        s.timeline_markers.new(label,frame=f)
    bpy.ops.object.camera_add()
    s.camera=bpy.context.object
    lamp((-2,-3.5,4),(0,0,1),(2.3,.8),(1,.89,.76),235)
    lamp((2,-1.6,2),(0,0,1.2),(.16,2.4),(.5,.92,1),48)
    lamp((-.1,.74,2.82),(0,0,1.15),(3,.18),(1,.57,.24),126)
    s['Take SHA256']=sha(ROOT/'takes/drop/animation.json')
    s['Time']='Ordinary seconds. Keys at frame 1 through 130.5. Frame 131 is a viewport hold.'
    s['Story']='A ball falls onto a brass sound plate. Three successive impacts.'
    s.frame_set(17);view(0,2.94)
    save(D/'Hang-Time-Original.blend')

def save(path):
    bpy.context.preferences.filepaths.save_version=0
    clear_file_browser_paths()
    bpy.ops.wm.save_as_mainfile(filepath=str(path),compress=True)

def open_scene(path):
    bpy.ops.wm.open_mainfile(filepath=str(path),load_ui=False,use_scripts=False)
    s=bpy.context.scene
    if s['Take SHA256']!=sha(ROOT/'takes/drop/animation.json') or len(bpy.data.texts)>0:
        raise RuntimeError('Different artist data or embedded scripts')
    if s.render.fps!=FPS or s.render.fps_base!=1: raise RuntimeError('Different timebase')
    return s

def channel(ob):
    allc=list(channels(ob))
    if len(allc)!=1 or allc[0].data_path!='location' or allc[0].array_index!=2:
        raise RuntimeError('Unexpected channels')
    return allc[0]

def extract(ob):
    c=channel(ob)
    k=c.keyframe_points
    if len(k)!=len(TAKE['keys_frame_height']): raise RuntimeError('Key count')
    spans=[]
    for i in range(len(k)-1):
        q=request(c,i,fps=FPS,position=0,velocity=0,acceleration=0,tolerance=0)
        spans.append(dict(at=str((F.from_float(k[i].co.x)-1)/FPS),duration=q['duration'],controls=q['controls']))
    return dict(keys=[[str(F.from_float(pt.co.x)),str(F.from_float(pt.co.y))] for pt in k],
        modes=[[pt.interpolation,pt.handle_left_type,pt.handle_right_type] for pt in k],spans=spans)

def compare():
    s=open_scene(D/'Hang-Time-Original.blend')
    before=s.objects['Original']
    copy=before.copy();copy.data=before.data;copy.name=NAMES[1]
    copy.animation_data.action=before.animation_data.action.copy()
    s.collection.objects.link(copy)
    if before.animation_data.action==copy.animation_data.action:raise RuntimeError('Shared action')
    before.location.x=0;copy.location.x=2.48
    pedestal(2.48,'B')
    # Extend the original fluted backdrop to the far right of the comparison.
    bpy.data.objects['Wall'].dimensions.x=10
    glass=bpy.data.materials['Petrol glass']
    for i in range(53,71):
        cube('Flute',(i*.06,1.204,1.),(.036,.048,4.68),glass,.016)
    lamp((4.6,-2.1,3.3),(2.48,0,1),(.75,1.8),(1,.84,.68),148)
    s.name='Hang Time  •  Comparison'
    repair=json.loads((D/'repair.json').read_text())
    if repair['source']!=sha(D/'before.json'):raise RuntimeError('Input changed since analysis')
    if extract(before)!=json.loads((D/'before.json').read_text()):
        raise RuntimeError('Original changed')
    curve=channel(copy)
    keys=curve.keyframe_points
    for i in repair['patch']:
        j=i['span'];a,b=keys[j],keys[j+1];ctrl=i['controls']
        a.handle_right_type='FREE';b.handle_left_type='FREE'
        a.handle_right=(float(F.from_float(a.co.x)+FPS*F(ctrl[1][0])),float(F(ctrl[1][1])))
        b.handle_left=(float(F.from_float(a.co.x)+FPS*F(ctrl[2][0])),float(F(ctrl[2][1])))
    curve.update()
    s.frame_set(17)
    s['Method']='Left uses the captured Original keys and automatic Blender handles. Right uses solved free handles. Both actions have identical keys.'
    view(1.24,5.15)
    save(D/'Hang-Time-Comparison.blend')

def inspect(path,out,pair):
    scene=open_scene(path)
    names=NAMES if pair else NAMES[:1]
    objects=[scene.objects[n] for n in names]
    curves=[extract(ob) for ob in objects]
    for i,b in enumerate(objects):
        if abs(max(p.co.length for p in b.data.vertices)-.16)>1e-6:raise RuntimeError('Radius mismatch')
        if list(b.scale)!=[1,1,1] or b.location.y!=0 or abs(b.location.x-i*2.48)>1e-6:
            raise RuntimeError('Inconsistent centers')
    if pair and curves[0]['keys']!=curves[1]['keys']:raise RuntimeError('Pose changed')
    if pair and curves[0]!=json.loads((out/'before.json').read_text()):raise RuntimeError('Track replaced')
    dump(out/('after.json' if pair else 'before.json'),curves[-1])
    z=bytearray()
    for i in range(FRAMES):
        k,r=divmod(i*FPS,RATE)
        scene.frame_set(1+k,subframe=r/RATE)
        dg=bpy.context.evaluated_depsgraph_get()
        for ob in objects:
            z.extend(struct.pack('<f',ob.evaluated_get(dg).matrix_world.translation.z))
    if pair and (out/'before.f32').read_bytes()!=b''.join(z[i:i+4] for i in range(0,len(z),8)):
        raise RuntimeError('Original changed after duplication')
    file=out/('drop.f32' if pair else 'before.f32')
    file.write_bytes(z)
    d=dict(version=bpy.app.version_string,scene=path.name,scene_sha256=sha(path),track_sha256=sha(file),
           tracks=names,cadence=RATE,count=FRAMES,keys=len(curves[0]['keys']))
    dump(out/('drop-capture.json' if pair else 'before-capture.json'),d)
    print(d,flush=True)

def main():
    task=sys.argv[sys.argv.index('--')+1]
    if task=='before':
        author();inspect(D/'Hang-Time-Original.blend',D,False)
    elif task=='compare':
        compare();inspect(D/'Hang-Time-Comparison.blend',D,True)
    elif task=='replay':
        out=D/'replay';out.mkdir(parents=True,exist_ok=True)
        for name,pair in [('Hang-Time-Original.blend',False),('Hang-Time-Comparison.blend',True)]:
            inspect(D/name,out,pair)
    else:raise ValueError('Expected before, compare or replay')
if __name__=='__main__': main()
