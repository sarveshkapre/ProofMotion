"""Author the instrument using only the installed extension for its flights."""
import sys,math,bpy
from pathlib import Path
from mathutils import Vector
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base),str(base.parent)]
from score import *
from tools.portable import clear_file_browser_paths
from bl_ext.user_default import proofmotion

bpy.ops.wm.read_homefile(use_empty=True)
def mat(name,rgb,metal,rough):
    m=bpy.data.materials.new(name)
    m.diffuse_color=(*rgb,1)
    p=m.node_tree.nodes.get('Principled BSDF')
    for n,v in [('Base Color',(*rgb,1)),('Metallic',metal),('Roughness',rough)]:
        p.inputs[n].default_value=v
    return m
brass=mat('Burnished brass',(.73,.37,.09),.8,.22)
edge=mat('Champagne gold',(.99,.72,.34),.72,.17)
dark=mat('Smoked bronze',(.049,.026,.018),.6,.34)
water=mat('Still water',(.018,.071,.082),.56,.13)
glass=mat('Tourmaline',(.024,.55,.47),.23,.117)
p=glass.node_tree.nodes.get('Principled BSDF')
p.inputs['Transmission Weight'].default_value=.45
p.inputs['Coat Weight'].default_value=.57

def finish(name,m):
    obj=bpy.context.object
    obj.name=name
    obj.data.materials.append(m)
    bpy.ops.object.shade_smooth_by_angle()
    return obj

def shaft(name,x,y,lo,hi,r,m):
    bpy.ops.mesh.primitive_cylinder_add(vertices=64,radius=r,depth=hi-lo,location=(x,y,(lo+hi)/2))
    o=finish(name,m)
    bevel=o.modifiers.new("Turned edge",'BEVEL')
    bevel.width=min(.015,(hi-lo)*.2)
    bevel.segments=3
    return o

def rail(points):
    c=bpy.data.curves.new('Release rail','CURVE')
    c.dimensions='3D'
    c.bevel_depth=.034
    c.bevel_resolution=4
    c.materials.append(brass)
    spline=c.splines.new('POLY')
    spline.points.add(len(points)-1)
    for p,xyz in zip(spline.points,sorted(points)):
        p.co=(*xyz,1)
    o=bpy.data.objects.new('Release rail',c)
    bpy.context.scene.collection.objects.link(o)

def aim(obj,p):
    obj.rotation_euler=(Vector(p)-obj.location).to_track_quat('-Z','Y').to_euler()

def set_stage(k,name,g):
    if k:
        bpy.ops.scene.new(type='NEW')
    s=bpy.context.scene
    s.name=name
    s.render.fps=FPS
    s.render.fps_base=1
    s.render.resolution_x=1920
    s.render.resolution_y=1080
    s.render.resolution_percentage=100
    s.frame_start=1
    s.frame_end=540 if k==1 else 480
    s.unit_settings.system='METRIC'
    s.gravity=(0,0,-g)
    s.use_gravity=True
    s.world=bpy.data.worlds.new('Night')
    s.world.color=(.019,.035,.051)
    bpy.ops.mesh.primitive_plane_add(size=200)
    finish('Reflection pool',water)
    bpy.ops.object.camera_add(location=(2,-18,6.3))
    s.camera=bpy.context.object
    s.camera.data.lens=43
    aim(s.camera,(0,.6,3))
    for pos,size,w,color in [((-4,-4,9),6,1600,(1,.76,.46)),((3,3,8),5,2200,(.5,.84,1)),
                             ((6,-3,4),4,550,(1,.46,.24))]:
        bpy.ops.object.light_add(type='AREA',location=pos)
        light=bpy.context.object
        light.data.energy=w
        light.data.color=color
        light.data.shape='DISK'
        light.data.size=size
        aim(light,(0,0,2))
    points=[]
    marbles=[]
    for i in range(12):
        part0=part(k,i)
        x,y,z,top=[part0[a] for a in ('x','y','z','top')]
        z0=z-RADIUS
        shaft("Resonator",x,y,-.2,z0-.10,.285,brass)
        shaft("Collar",x,y,z0-.17,z0-.04,.326,dark)
        shaft("Chime",x,y,z0-.08,z0,.39,edge)
        for h in [.11,.16,z0-.24,z0-.21]:
            shaft("Fillet",x,y,h-.012,h+.012,.298,edge)
        shaft("Guide",x,y+.46,-.1,top+.14,.047,brass)
        shaft("Release",x,y+.46,top-.09,top+.09,.112,edge)
        points.append((x,y+.46,top))
        bpy.ops.mesh.primitive_uv_sphere_add(segments=48,ring_count=24,radius=RADIUS,location=(x,y,top))
        o=finish(f'{k+1} · Marble {i+1:02}',glass)
        o["note_index"]=i
        marbles.append(o)
        assert bpy.ops.proofmotion.start()=={'FINISHED'}
        f=o.pm_flight
        f.start=part0['start']
        f.end=part0['end']
        f.goal=(x,y,z)
        if k<2:
            f.pin_v=True
            f.pin_p=False
        f.tolerance=.01
        f.preview=False
        assert bpy.ops.proofmotion.apply()=={'FINISHED'}
        s.timeline_markers.new(f"Chime {i+1:02}",frame=f.end)
    rail(points)
    bpy.ops.object.select_all(action='DESELECT')
    marbles[0].select_set(True)
    bpy.context.view_layer.objects.active=marbles[0]
    s.frame_set(1)
    return s

scenes=[set_stage(i,name,g) for i,(name,g,_) in enumerate(TAKES)]
bpy.context.window.scene=scenes[0]
for screen in bpy.data.screens:
    for a in screen.areas:
        if a.type=='VIEW_3D':
            v=a.spaces.active
            v.region_3d.view_perspective='CAMERA'
            v.region_3d.view_camera_zoom=10
            v.shading.color_type='MATERIAL'
            v.shading.show_cavity=True
            v.overlay.show_overlays=False
clear_file_browser_paths()
bpy.context.preferences.filepaths.save_version=0
bpy.ops.wm.save_as_mainfile(filepath=str(Path.cwd()/'Orchestra.blend'),compress=False)
