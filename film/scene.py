"""Offline Blender 5.3 authoring and readback. No script is embedded in the blend."""
import bpy, sys, struct, json, math, hashlib, os
from mathutils import Vector
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from stage import *
sys.path.insert(0,str(ROOT))
from tools.portable import clear_file_browser_paths

def material(name,color,metal=0,rough=.3,power=0):
    m=bpy.data.materials.new(name)
    m.diffuse_color=(*color,1)
    if m.node_tree is None: m.use_nodes=True
    node=m.node_tree.nodes.get('Principled BSDF')
    for key,value in [('Base Color',(*color,1)),('Metallic',metal),('Roughness',rough),
                      ('Emission Color',(*color,1)),('Emission Strength',power)]:
        node.inputs[key].default_value=value
    return m

def finish_object(name,m):
    ob=bpy.context.object
    ob.name=name
    ob.data.materials.append(m)
    for f in ob.data.polygons:f.use_smooth=True
    return ob

def rod(name,a,b,r,m):
    a,b=Vector(a),Vector(b)
    bpy.ops.mesh.primitive_cylinder_add(vertices=48,radius=r,depth=(a-b).length,location=(a+b)/2)
    ob=finish_object(name,m)
    ob.rotation_euler=(b-a).to_track_quat('Z','Y').to_euler()
    return ob

def hoop(name,loc,r,wire_radius,m):
    bpy.ops.mesh.primitive_torus_add(major_segments=360,minor_segments=16,location=loc,major_radius=r,
                                   minor_radius=wire_radius,rotation=(math.pi/2,0,0))
    return finish_object(name,m)

def panel(pos,col,watts,size):
    bpy.ops.object.light_add(type='AREA',location=pos)
    l=bpy.context.object;l.data.energy=watts;l.data.color=col;l.data.shape='RECTANGLE'
    l.data.size=size[0]; l.data.size_y=size[1]
    l.rotation_euler=(Vector((0,0,1))-l.location).to_track_quat('-Z','Y').to_euler()

def slider(name,main,collar,lining):
    # The 11–60–61 cross-section makes both contact rims exact in the design.
    m=112
    n=72
    beta=math.acos(BORE/B)
    profile=[(B*math.cos(phi),B*math.sin(phi)) for phi in (beta*(2*k/n-1) for k in range(n+1))]
    profile[0]=(BORE,-CAP); profile[-1]=(BORE,CAP)
    verts=[(r*math.cos(2*math.pi*i/m),r*math.sin(2*math.pi*i/m),z) for r,z in profile for i in range(m)]
    fs=[]
    for k in range(n+1):
        k2=(k+1)%(n+1)
        for i in range(m):
            j=(i+1)%m
            fs.append((k*m+i,k*m+j,k2*m+j,k2*m+i))
    mesh=bpy.data.meshes.new(name+' • drilled shell')
    mesh.from_pydata(verts,[],fs); mesh.update()
    if mesh.validate():raise RuntimeError('invalid drilled shell')
    for mat in [main,collar,lining]:mesh.materials.append(mat)
    for f in mesh.polygons:
        k=f.index//m
        f.use_smooth=True
        f.material_index=2 if k==n else 1 if abs(profile[k][1]+profile[k+1][1])*.5>.052 else 0
    for e in mesh.edges:
        a,b=e.vertices
        if a//m==b//m and a//m in (0,n):
            e.use_edge_sharp=True
    ob=bpy.data.objects.new(name,mesh)
    bpy.context.scene.collection.objects.link(ob)
    ob.rotation_mode='QUATERNION'
    ob['outer_radius_m']=B;ob['bore_radius_m']=BORE;ob['rim_m']=CAP
    return ob

axis=Vector((0,0,1))
def key(ob,attribute,f,value):
    setattr(ob,attribute,value)
    ob.keyframe_insert(attribute,frame=1+f)

def build_scene():
    bpy.ops.wm.read_factory_settings(use_empty=True)
    bpy.context.preferences.edit.keyframe_new_interpolation_type='CONSTANT'
    s=bpy.context.scene;s.name='The Broken Circle'
    s.render.engine='CYCLES';s.cycles.samples=32;s.cycles.use_denoising=True
    s.render.fps=FPS;s.frame_start=1;s.frame_end=COUNT
    s.render.resolution_x=3840;s.render.resolution_y=2160;s.render.resolution_percentage=100
    s.world=bpy.data.worlds.new('Nocturne');s.world.color=(.012,.019,.028)
    gold=material('Champagne brass',(.86,.47,.15),.93,.19)
    wire=material('Silver gilt',(.78,.53,.275),.8,.16,.12)
    silver=material('Polished platinum',(.72,.83,.92),.96,.112)
    teal=material('Petrol enamel',(.004,.5,.65),.79,.13,.18)
    onyx=material('Blackened brass',(.012,.027,.034),.69,.24)
    amber=material('Amber light',(1,.39,.055),.2,.3,5)
    aqua=material('Cyan light',(.004,.68,.85),.2,.26,4)
    def foot(p,r):
        out=[]
        for k,z,m in [(1,p.z,gold),(1.52,-.166,onyx),(1.9,-.195,gold)]:
            out.append(rod('Anchor',(p.x,p.y,-.21),(p.x,p.y,z),k*r,m))
        return out
    foot(Vector((0,.83,-.156)),.044)
    beads=[];markers=[];rails=[]
    for i,b in enumerate(START['control']):
        label='Lane %d'%(i+1)
        bpy.ops.object.empty_add(type='PLAIN_AXES',location=b)
        marker=bpy.context.object;marker.name='Release %d'%(i+1);marker.empty_display_size=.008
        marker.hide_render=True;markers.append(marker)
        specs=[('Guide',0,-.118,.118,AXLE,wire)]
        for side in (-1,1):
            for tag,lo,hi,r,m in [('Ferrule',CAP,.115,.022,gold),('Inlay',.089,.094,.023,aqua if i==0 else amber),
                                   ('End cap',.115,.131,.028,onyx)]:
                specs.append((tag,side,lo,hi,r,m))
        parts=[]
        for tag,side,lo,hi,r,m in specs:
            ob=rod(label+' • '+tag,(0,0,-.5),(0,0,.5),r,m);ob.rotation_mode='QUATERNION'
            parts.append((ob,side,lo,hi))
        rails.append((parts,foot(Vector((0,b[1],-.1)),.018)))
        beads.append(slider('Slider %d'%(i+1),teal if not i else silver,gold,onyx))
    for f in (0,19*FPS,80*FPS):
        for i,start in enumerate(shot(f)['starts']):
            if i>0 and f!=0:continue
            b=Vector(start);o=Vector((0,b.y,0));v=(b-o).normalized()
            L=(b-o).length
            rot=axis.rotation_difference(v)
            key(markers[i],'location',f,b)
            key(beads[i],'rotation_quaternion',f,rot)
            for ob,side,lo,hi in rails[i][0]:
                u,z=(lo,L+hi) if side==0 else (L+lo,L+hi) if side==1 else (-hi,-lo)
                key(ob,'location',f,o+((u+z)/2)*v)
                key(ob,'rotation_quaternion',f,rot)
                key(ob,'scale',f,(1,1,z-u))
            pt=o-v*.1225
            for k,ob in enumerate(rails[i][1]):
                z=[pt.z,-.166,-.195][k]
                key(ob,'location',f,(pt.x,pt.y,(z-.21)/2))
                key(ob,'scale',f,(1,1,(z+.21)/[.11,.044,.015][k]))
    for r,d,m in [(1.32,.022,gold),(1.268,.004,wire),(1.357,.005,gold)]:
        hoop('Observatory',(0,.83,1),r,d,m)
    rod('Plinth',(0,0,-.50),(0,0,-.39),1.54,onyx)
    rod('Upper plinth',(0,0,-.39),(0,0,-.21),1.44,onyx)
    rod('Inlay',(0,0,-.236),(0,0,-.228),1.444,gold)
    rod('Studio floor',(0,0,-.52),(0,0,-.50),30,onyx)
    for i in range(120):
        a=i*math.pi/60
        d=Vector((math.sin(a),0,math.cos(a)));c=Vector((0,.83,1))
        rod('Scale',c+(1.232 if i%5==0 else 1.25)*d,c+1.265*d,.002,gold)
    rings=[hoop('Gold radius',(0,.69,1),1.,.0045,amber),hoop('Blue radius',(0,.72,1),1.,.0045,aqua)]
    panel((-2,-2,3.4),(1,.88,.72),520,(1,4))
    panel((3,.8,2),(.44,.93,1),650,(.65,4))
    panel((0,-2,4.3),(1,.94,.85),300,(4,.55))
    panel((-2,2,1),(1,.58,.25),310,(.42,4))
    bpy.ops.object.camera_add()
    cam=bpy.context.object;cam.name='Orthographic lens';s.camera=cam
    cam.data.type='ORTHO';cam.rotation_mode='QUATERNION'
    for sec,tag in [(0,'Overture'),(4.25,'One circle'),(8,'Release I'),(13,'Unison'),
                    (16,'Reference'),(19,'+50 mm'),(28,'Release II'),(32.4,'Slope'),
                    (39.5,'Projection'),(44,'Two radii'),(51,'Center diagram'),(58,'Four • freeze'),
                    (62,'Resume'),(AUDIO_LATE,'Five'),(68,'Reset'),(70,'Real time'),
                    (74,'Inverse design'),(80,'Start down the same slope'),(84,'Release III'),
                    (90,'New tie'),(92,'End title')]:
        s.timeline_markers.new(tag,frame=round(FPS*sec)+1)
    show=[None,None]
    for f in range(COUNT):
        v=shot(f)
        for ob,p in zip(beads,v['positions']):
            key(ob,'location',f,p)
        key(cam,'location',f,v['eye'])
        key(cam,'rotation_quaternion',f,(Vector(v['focus'])-Vector(v['eye'])).to_track_quat('-Z','Y'))
        key(cam.data,'ortho_scale',f,v['width'])
        for k,ring in enumerate(rings):
            r=v['r1' if k==0 else 'r2']
            key(ring,'location',f,(0.,.69+.03*k,r))
            key(ring,'scale',f,(r,r,r))
            on=v['gold' if k==0 else 'cyan']>.03
            if on!=show[k]:
                key(ring,'hide_render',f,not on)
                key(ring,'hide_viewport',f,not on)
                show[k]=on
    # Python insertion can ignore the UI default. Lock each strip explicitly.
    for action in bpy.data.actions:
        for layer in action.layers:
            for strip in layer.strips:
                for bag in strip.channelbags:
                    for channel in bag.fcurves:
                        for k in channel.keyframe_points:
                            k.interpolation='CONSTANT'
                        channel.update()
    s.frame_set(1+48*FPS)
    for a in bpy.context.screen.areas:
        if a.type=='VIEW_3D':
            a.spaces.active.region_3d.view_perspective='CAMERA'
            a.spaces.active.overlay.show_overlays=False
            a.spaces.active.shading.color_type='MATERIAL'
    s['Model']='Five frictionless drilled sliders in five parallel planes. Exact motion from ProofMotion.'
    s['Unit']='One metre. Gravity = 9.81 m/s². Independent endpoint catches.'
    s['Playback']='30 fps. Each key is a sample. Use film/stage.py and Metal for the finished optics and diagrams.'
    s['Edits']='Move the first start outward by 50 mm, then shorten the new track by 87.820639 mm.'
    s['Timeline']='Frame numbers start at 1. Main release 841. Freeze 1741, resume 1861, fifth at 1907. Real speed 2101.'
    s['Motion SHA256']=hashlib.sha256((D/'motion.json').read_bytes()).hexdigest()
    bpy.context.preferences.filepaths.save_version=0
    clear_file_browser_paths()
    bpy.ops.wm.save_as_mainfile(filepath=str(D/'The-Broken-Circle.blend'),compress=True)

def extract(source,outfile):
    bpy.ops.wm.open_mainfile(filepath=str(source),load_ui=False,use_scripts=False)
    s=bpy.context.scene;cam=s.camera
    if s['Motion SHA256']!=hashlib.sha256((D/'motion.json').read_bytes()).hexdigest():
        raise RuntimeError("stale motion input")
    assert s.frame_end==COUNT and len(bpy.data.texts)==0
    beads=[s.objects['Slider %d'%i] for i in range(1,6)]
    markers=[s.objects['Release %d'%i] for i in range(1,6)]
    rings=[s.objects['Gold radius'],s.objects['Blue radius']]
    rods=[s.objects['Lane %d • Guide'%i] for i in range(1,6)]
    collars=[s.objects['Lane %d • Ferrule'%i] for i in range(1,6)]
    for ob in beads:
        mesh=ob.data
        assert len(mesh.vertices)-len(mesh.edges)+len(mesh.polygons)==0
        assert max(abs(v.co.length-B) for v in mesh.vertices)<1e-7
        assert abs(min(math.hypot(v.co.x,v.co.y) for v in mesh.vertices)-BORE)<1e-7
        assert abs(max(v.co.z for v in mesh.vertices)-CAP)<1e-7
    err=axiserr=cameraerr=rerr=railerr=0.
    with outfile.open('wb') as out:
        for f in range(COUNT):
            s.frame_set(f+1)
            row=shot(f); M=cam.matrix_world
            right,up,back=[M.to_3x3().col[i].copy() for i in range(3)]
            O=M.translation-8*back
            actual=[tuple(ob.matrix_world.translation) for ob in beads]
            starts=[tuple(ob.matrix_world.translation) for ob in markers]
            err=max(err,max(math.dist(a,b) for a,b in zip(row['positions'],actual)))
            cameraerr=max(cameraerr,math.dist(row['focus'],O),abs(cam.data.ortho_scale-row['width']))
            for b,p,q,rod,collar in zip(beads,starts,row['starts'],rods,collars):
                v=Vector((p[0],0,p[2])).normalized()
                axiserr=max(axiserr,math.dist(p,q),math.dist(b.matrix_world.to_3x3().col[2],v))
                o=Vector((0.,q[1],0.))
                railerr=max(railerr,math.dist(rod.matrix_world@Vector((0,0,-.5)),o-v*.118),
                            math.dist(rod.matrix_world@Vector((0,0,.5)),Vector(q)+v*.118),
                            math.dist(collar.matrix_world@Vector((0,0,.5)),o-v*CAP),
                            abs(rod.matrix_world.to_scale().x-1.))
            if row['gold'] or row['cyan']: assert math.dist(back,(0,-1,0))<.00001
            r1,r2=[ob.scale.x for ob in rings]
            for k,r in enumerate((r1,r2)):
                assert rings[k].location.z==r==rings[k].scale.y
                rerr=max(rerr,abs(r-row['r1' if k==0 else 'r2']))
            block=[*O,cam.data.ortho_scale,*right,row['blur'],*up,row['gold'],*back,r1]
            for p in actual:block.extend((*p,B))
            for p in starts:block.extend((*p,AXLE))
            block.extend((f/FPS,row['dt'],r2,row['cyan'],row['kind'],row['diagram'],
                          row['flashA'],row['flashB'],row['dx'],row['dr'],row['diff'],0.))
            out.write(struct.pack('<68f',*block))
    info=dict(frames=COUNT,center_norm_error_m=err,radius_error_m=rerr,axis_or_start_error=axiserr,rail_and_collar_error=railerr,
              camera_error=cameraerr,blender=bpy.app.version_string,
              camera_sha256=hashlib.sha256(outfile.read_bytes()).hexdigest(),
              scene_sha256=hashlib.sha256(source.read_bytes()).hexdigest())
    print(json.dumps(info),flush=True)
    assert err<1.5e-7 and rerr<1.e-7 and cameraerr<1.e-5 and axiserr<1.e-6 and railerr<1.e-6
    outfile.with_suffix('.json').write_text(json.dumps(info,indent=2)+'\n')

if '--' in sys.argv:
    src,dest=sys.argv[sys.argv.index('--')+1:]
    extract(Path(src).resolve(),Path(dest).resolve())
else:
    build_scene()
    extract(D/'The-Broken-Circle.blend',D/'camera.bin')
