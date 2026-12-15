"""Blender 5.3 adapter for tools/track.py. This file runs only inside Blender.

World-space centers are written back from a reopened file. Guide curves are
technical centerlines. A zero-radius body is an empty, never a larger surrogate.
"""
import bpy, sys, json, struct
from pathlib import Path
from fractions import Fraction as F
from mathutils import Vector
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from tools.portable import clear_file_browser_paths

def vec(p): return Vector(tuple(float(F(x)) for x in p))
def name(i): return f'PM / Body {i:03}'
def material(label,rgb,metal,rough):
    mat=bpy.data.materials.new(label)
    mat.diffuse_color=(*rgb,1)
    if mat.node_tree is None:mat.use_nodes=True
    shader=mat.node_tree.nodes['Principled BSDF'].inputs
    shader['Base Color'].default_value=(*rgb,1)
    shader['Metallic'].default_value=metal
    shader['Roughness'].default_value=rough
    return mat

def create(job,dest):
    g,guides=job['world']
    positions=job['positions']
    bpy.ops.wm.read_factory_settings(use_empty=True)
    scene=bpy.context.scene
    scene.name='ProofMotion'
    scene.render.fps=job['fps']
    scene.frame_start=1
    scene.frame_end=len(positions)
    scene.unit_settings.system='METRIC'
    scene.gravity=vec(g)
    scene['clock_unit_sq'],scene['clock_offset'],scene['clock_step']=job['clock']
    scene.world=bpy.data.worlds.new('Studio')
    scene.world.color=(.024,.032,.044)
    scene.render.engine='CYCLES'
    scene.cycles.samples=24
    scene.render.resolution_x=1600; scene.render.resolution_y=900; scene.render.resolution_percentage=100
    mats=[material('Porcelain',(.8,.82,.87),.23,.18),material('Enamel',(.018,.44,.56),.65,.21),
          material('Gold',(.84,.44,.085),.68,.22)]
    wire=material('Guide',(.30,.40,.47),.55,.28)
    pts=[vec(p) for a,b,_ in guides for p in (a,b)]
    center=sum(pts,Vector((0,0,0)))/len(pts)
    reach=max((p-center).length+float(F(guides[i//2][2])) for i,p in enumerate(pts))
    if not reach>1.e-6: raise ValueError('scene too small for this visualization')
    for i,(a,b,r) in enumerate(guides):
        radius=float(F(r))
        if radius==0:
            bpy.ops.object.empty_add(type='SPHERE',radius=reach/60,location=vec(a))
        else:
            bpy.ops.mesh.primitive_uv_sphere_add(segments=48,ring_count=32,radius=radius,location=vec(a))
            obj=bpy.context.object
            obj.data.materials.append(mats[(i+1)%len(mats)])
            for face in obj.data.polygons: face.use_smooth=True
        obj=bpy.context.object; obj.name=name(i); obj['radius_exact']=r
        for f,row in enumerate(positions,1):
            obj.location=vec(row[i]); obj.keyframe_insert(data_path='location',frame=f)
        curve=bpy.data.curves.new(f'Centerline {i:03}','CURVE')
        curve.dimensions='3D'
        curve.bevel_depth=.0022*reach
        curve.bevel_resolution=3
        piece=curve.splines.new('POLY')
        piece.points.add(1)
        for pt,p in zip(piece.points,(a,b)):
            pt.co=(*vec(p),1)
        curve.materials.append(wire)
        line=bpy.data.objects.new(f'PM / Axis {i:03}',curve);scene.collection.objects.link(line)
    # The motion is specified at discrete frame times. Hold every coordinate
    # until the next sample. No undocumented cubic in-betweens.
    for act in bpy.data.actions:
        for layer in act.layers:
            for strip in layer.strips:
                for bag in strip.channelbags:
                    for ch in bag.fcurves:
                        for key in ch.keyframe_points:key.interpolation='CONSTANT'
                        ch.update()
    for axis,intensity in [((-2,-3,4),295),((3,1,1),210),((1,2,3),265)]:
        bpy.ops.object.light_add(type='AREA',location=center+reach*Vector(axis))
        obj=bpy.context.object
        obj.data.energy=intensity*reach*reach
        obj.data.size=2*reach
        obj.rotation_euler=(center-obj.location).to_track_quat('-Z','Y').to_euler()
    bpy.ops.object.camera_add(location=center+reach*Vector((2.7,-6,2.25)))
    cam=bpy.context.object
    scene.camera=cam
    cam.data.type='ORTHO'
    cam.data.ortho_scale=4.15*reach
    cam.data.clip_start=min(.1,reach*.01)
    cam.data.clip_end=max(10,reach*11)
    cam.rotation_euler=(center-cam.location).to_track_quat('-Z','Y').to_euler()
    scene.frame_set(1)
    bpy.ops.object.select_all(action='DESELECT')
    for area in bpy.context.screen.areas:
        if area.type=='VIEW_3D':
            area.spaces.active.region_3d.view_perspective='CAMERA'
            area.spaces.active.overlay.show_overlays=False
            area.spaces.active.shading.color_type='MATERIAL'
    clear_file_browser_paths()
    bpy.ops.wm.save_as_mainfile(filepath=str(dest),compress=True)

def readback(job,src,out):
    bpy.ops.wm.open_mainfile(filepath=str(src),load_ui=False,use_scripts=False)
    scene=bpy.context.scene
    if scene.frame_start!=1 or scene.frame_end!=len(job['positions']) or scene.render.fps!=job['fps']:
        raise ValueError('inconsistent scene clock')
    with out.open('xb') as dest:
        for f in range(1,scene.frame_end+1):
            scene.frame_set(f)
            dg=bpy.context.evaluated_depsgraph_get()
            for i in range(len(job['world'][1])):
                body=bpy.data.objects[name(i)].evaluated_get(dg)
                dest.write(struct.pack('<fff',*body.matrix_world.translation))

if __name__=='__main__':
    request,dest,raw=map(Path,sys.argv[sys.argv.index('--')+1:])
    job=json.loads(request.read_text())
    create(job,dest)
    readback(job,dest,raw)
