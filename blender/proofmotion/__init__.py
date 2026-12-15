# SPDX-License-Identifier: GPL-3.0-or-later
"""ProofMotion for Blender. Free flight in world coordinates, one unit per metre."""
import json
import math
import textwrap
from pathlib import Path
from fractions import Fraction as Q
import bpy
from bpy.props import (IntProperty, FloatVectorProperty, BoolProperty,
                       PointerProperty, StringProperty, FloatProperty)
from bpy.types import Operator, Panel, PropertyGroup
from bpy_extras.io_utils import ExportHelper
from .flight import solve, at, request, assess


class PM_Flight(PropertyGroup):
    start: IntProperty(name="Release frame", default=1, min=-1048574, max=1048574)
    end: IntProperty(name="Arrival frame", default=49, min=-1048574, max=1048574)
    origin: FloatVectorProperty(name="Release", subtype='XYZ')
    goal: FloatVectorProperty(name="Destination", subtype='XYZ', default=(3,0,0))
    target: PointerProperty(type=bpy.types.Object, name="Target",
        description="Optional stationary object. Its world origin replaces Destination")
    velocity: FloatVectorProperty(name="Velocity", subtype='XYZ')
    pin_p: BoolProperty(name="Lock release", default=True)
    pin_v: BoolProperty(name="Lock velocity", default=False)
    preview: BoolProperty(name="Show flight in viewport", default=True)
    tolerance: FloatProperty(name="Tolerance (mm per axis)",default=0.1,min=0.000001,precision=6)
    ready: BoolProperty()
    original: PointerProperty(type=bpy.types.Action)
    original_location: FloatVectorProperty()
    take: PointerProperty(type=bpy.types.Action)


def guard(o):
    if not o or o.mode != 'OBJECT' or not o.is_editable:
        raise ValueError("Select an editable object in Object Mode")
    if o.parent or o.constraints or o.rigid_body or any(o.delta_location) or any(o.lock_location):
        raise ValueError("Use an unrigged object with free location")
    ad = o.animation_data
    if ad:
        if ad.drivers or ad.nla_tracks or ad.use_tweak_mode:
            raise ValueError("Drivers and NLA are unsupported")
        if ad.action and (len(ad.action.slots)!=1 or ad.action_blend_type!='REPLACE'
                          or ad.action_influence != 1 or ad.action_extrapolation != 'HOLD'):
            raise ValueError("Use a single unmixed action with Hold")
        if o.pm_flight.take and o.pm_flight.take != ad.action:
            raise ValueError("Reattach the ProofMotion action first")
    elif o.pm_flight.take:
        raise ValueError("The ProofMotion action was detached")


def plan(o, scene):
    guard(o)
    f=o.pm_flight
    if not f.ready:
        raise ValueError("Set a release point first")
    if scene.animation_data and (scene.animation_data.action or scene.animation_data.drivers
                                 or scene.animation_data.nla_tracks):
        raise ValueError("Use a scene with constant settings and gravity")
    if scene.unit_settings.scale_length != 1 or scene.unit_settings.system == 'IMPERIAL':
        raise ValueError("Use Metric or None at unit scale 1")
    r=scene.render
    if r.frame_map_old != r.frame_map_new:
        raise ValueError("Disable time remapping")
    target=f.goal
    if f.target:
        t=f.target
        if (t==o or t.parent or t.constraints or t.rigid_body or t.animation_data
                or t.name not in scene.objects or any(t.delta_location)):
            raise ValueError("Choose a stationary target in this scene")
        target=t.location
    rate=Q(r.fps)/Q(r.fps_base)
    duration=(f.end-f.start)/rate
    law=solve(f.origin,target,f.velocity,scene.gravity if scene.use_gravity else (0,0,0),
              duration,f.pin_p,f.pin_v)
    return law,duration,rate


def inspect(o, scene):
    """Return the current action's three requests. Recompute every time."""
    law,_,rate=plan(o,scene)
    f=o.pm_flight
    ad=o.animation_data
    if not ad or not ad.action:
        raise ValueError("Apply a flight first")
    ac=ad.action
    if (len(ac.layers)!=1 or len(ac.layers[0].strips)!=1
        or len(ac.layers[0].strips[0].channelbags)!=1 or ad.action_slot!=ac.slots[0]):
        raise ValueError("Use one active action slot and strip")
    bag=ac.layers[0].strips[0].channelbags[0]
    axes={c.array_index:c for c in bag.fcurves if c.data_path=='location'}
    if len(bag.fcurves)!=3 or set(axes)!={0,1,2}:
        raise ValueError("Expected only X, Y, Z location curves")
    return [request(axes[i],i,law,f.start,f.end,rate,Q(f.tolerance)/1000) for i in range(3)]


def report_for(reqs):
    verdicts=[assess(r) for r in reqs]
    bad=[f"{'XYZ'[i]} {s}" for i,(s,_) in enumerate(verdicts) if s!='certified']
    if bad:
        return ', '.join(bad),False
    bound=max(b for _,b in verdicts)
    ceiling=math.ceil(bound*1000000)
    if bound and ceiling>Q(reqs[0]['tolerance'])*1000000:
        return "Within tolerance on all axes",True
    return f"At most {ceiling/1000:g} mm per axis",True


def assign(o, action, location, scene):
    ad=o.animation_data_create()
    ad.action=action
    if action:
        ad.action_slot=action.slots[0]
    o.location=location
    scene.frame_set(scene.frame_current,subframe=scene.frame_subframe)


def apply_flight(o, scene):
    law,t,_=plan(o,scene)
    f=o.pm_flight
    old=o.animation_data.action if o.animation_data else None
    pos=tuple(o.location)
    previous=f.take
    action=bpy.data.actions.new("Flight · "+o.name)
    try:
        slot=action.slots.new('OBJECT',o.name)
        layer=action.layers.new("Free flight")
        strip=layer.strips.new(type='KEYFRAME')
        bag=strip.channelbags.new(slot)
        end=at(*law,t)
        for i,(p,v,g) in enumerate(zip(*law)):
            c=bag.fcurves.new("location",index=i)
            c.keyframe_points.add(2)
            a,b=c.keyframe_points
            a.co=(f.start,float(p))
            b.co=(f.end,float(end[i]))
            for k in (a,b):
                k.interpolation='BEZIER'
                k.handle_left_type=k.handle_right_type='FREE'
            a.handle_right=((2*f.start+f.end)/3,float(p+v*t/3))
            b.handle_left=((f.start+2*f.end)/3,float(end[i]-(v+g*t)*t/3))
            a.handle_left=(f.start-1,float(p))
            b.handle_right=(f.end+1,float(end[i]))
            c.update()
        f.take=action
        assign(o,action,law[0],scene)
        msg,ok=report_for(inspect(o,scene))
        if not ok:
            raise ValueError(msg+" at this precision")
    except Exception:
        f.take=previous
        assign(o,old,pos,scene)
        bpy.data.actions.remove(action)
        raise
    if not previous:
        f.original=old
        f.original_location=pos
    return msg


class PM_OT_start(Operator):
    bl_idname='proofmotion.start'
    bl_label='Use Current Position'
    bl_description="Read this object's location and the current frame as the release"
    bl_options={'REGISTER','UNDO'}
    def execute(self,context):
        o=context.active_object
        try:
            guard(o)
        except ValueError as e:
            self.report({'WARNING'},str(e))
            return {'CANCELLED'}
        f=o.pm_flight
        f.origin=o.location
        f.start=context.scene.frame_current
        if not f.ready or f.end<=f.start:
            f.end=f.start+context.scene.render.fps
        if not f.ready:
            f.goal=(o.location.x+3,o.location.y,o.location.z)
        f.ready=True
        return {'FINISHED'}


class PM_OT_demo(Operator):
    bl_idname='proofmotion.demo'
    bl_label='Try a Marble'
    bl_description="Add an example marble aimed at a new empty in one second"
    bl_options={'REGISTER','UNDO'}
    @classmethod
    def poll(cls,context):
        return context.mode=='OBJECT'
    def execute(self,context):
        x,y,z=context.scene.cursor.location
        bpy.ops.object.empty_add(type='CIRCLE',radius=.32,location=(x+2,y,z+.95))
        target=context.object
        target.name="Arrival"
        bpy.ops.mesh.primitive_uv_sphere_add(radius=.24,location=(x-2,y,z+.95))
        o=context.object
        o.name="Marble"
        bpy.ops.object.shade_smooth()
        bpy.ops.proofmotion.start()
        o.pm_flight.target=target
        return {'FINISHED'}


class PM_OT_field(Operator):
    bl_idname='proofmotion.field'
    bl_label="Set Scene Gravity"
    bl_description="Replace gravity for the entire scene. Apply Flight again to update the selected action"
    bl_options={'REGISTER','UNDO'}
    strength: FloatProperty(min=0,name="Downward acceleration",default=9.81)
    def execute(self,context):
        context.scene.use_gravity=True
        context.scene.gravity=(0,0,-self.strength)
        return {'FINISHED'}


class PM_OT_apply(Operator):
    bl_idname='proofmotion.apply'
    bl_label="Apply Flight"
    bl_description="Activate a new location action. Restore returns to the original action"
    bl_options={'REGISTER','UNDO'}
    def execute(self,context):
        try:
            msg=apply_flight(context.active_object,context.scene)
        except (ValueError,RuntimeError,OverflowError) as e:
            self.report({'WARNING'},str(e))
            return {'CANCELLED'}
        self.report({'INFO'},msg)
        return {'FINISHED'}


class PM_OT_restore(Operator):
    bl_idname='proofmotion.restore'
    bl_label="Restore Original"
    bl_options={'REGISTER','UNDO'}
    def execute(self,context):
        o=context.active_object
        f=o.pm_flight
        if not f.take or not o.animation_data or o.animation_data.action!=f.take:
            return {'CANCELLED'}
        if f.original and len(f.original.slots)!=1:
            self.report({'WARNING'},"Original action changed. Inspect its slots")
            return {'CANCELLED'}
        assign(o,f.original,f.original_location,context.scene)
        f.take=f.original=None
        f.preview=False
        return {'FINISHED'}


class PM_OT_export(Operator,ExportHelper):
    bl_idname='proofmotion.export'
    bl_label="Export for Lean"
    bl_description="Save the three current curve requests. Run the optional checker separately"
    filename_ext=".json"
    filter_glob: StringProperty(default="*.json",options={'HIDDEN'})
    def execute(self,context):
        try:
            data=inspect(context.active_object,context.scene)
            Path(self.filepath).write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
        except (ValueError,OSError) as e:
            self.report({'WARNING'},str(e))
            return {'CANCELLED'}
        return {'FINISHED'}


def preview():
    import gpu
    from gpu_extras.batch import batch_for_shader
    ctx=bpy.context
    o=ctx.active_object
    if not o or not o.pm_flight.ready or not o.pm_flight.preview or not ctx.space_data.overlay.show_overlays:
        return
    try:
        law,t,_=plan(o,ctx.scene)
    except ValueError:
        return
    coords=[at(*law,float(t)*i/64) for i in range(65)]
    shader=gpu.shader.from_builtin('UNIFORM_COLOR')
    shader.bind()
    def line(points,color):
        shader.uniform_float('color',color)
        batch_for_shader(shader,'LINE_STRIP',{'pos':points}).draw(shader)
    line(coords,(.1,.85,1,1))
    for i in (0,16,32,48,64):
        x,y,z=coords[i]
        r=max(.025,math.dist(coords[0],coords[32])*.025)
        line([(x+r*math.cos(j*math.pi/16),y,z+r*math.sin(j*math.pi/16))
              for j in range(33)],(1,.59,.11,1))


def warning(ui,message):
    for i,line in enumerate(textwrap.wrap(str(message),width=28)):
        ui.label(text=line,icon='BLANK1' if i else 'ERROR')


class PM_PT_flight(Panel):
    bl_label="Timed Flight"
    bl_category="ProofMotion"
    bl_idname="PM_PT_flight"
    bl_space_type='VIEW_3D'
    bl_region_type='UI'
    def draw(self,context):
        ui=self.layout
        o=context.active_object
        s=context.scene
        if not o or not o.pm_flight.ready:
            ui.operator('proofmotion.demo',icon='SPHERE')
            if o:
                ui.operator('proofmotion.start',icon='PIVOT_ACTIVE')
            ui.label(text="Use world coordinates in metres")
            return
        f=o.pm_flight
        ui.label(text=o.name,icon='OBJECT_DATA')
        ui.prop(f,'target')
        if not f.target:
            ui.prop(f,'goal')
        ui.prop(f,'start')
        ui.prop(f,'end')
        box=ui.box()
        row=box.row(align=True)
        row.prop(f,'pin_p')
        row.prop(f,'pin_v')
        if f.pin_p:
            box.prop(f,'origin',text='m')
            box.operator('proofmotion.start')
        if f.pin_v:
            box.prop(f,'velocity',text='m/s')
        box=ui.box()
        box.prop(s,'use_gravity',text='Use scene gravity')
        if s.use_gravity:
            box.prop(s,'gravity',text="m/s²")
        row=box.row(align=True)
        for name,value in [('Earth',9.81),('Moon',1.62),('Mars',3.71),('2g',19.62)]:
            row.operator('proofmotion.field',text=name).strength=value
        ui.prop(f,'tolerance')
        try:
            law,t,_=plan(o,s)
            ui.label(text=f"Flight time   {float(t):.3f} s")
            label,values=("Velocity (m/s)",law[1]) if f.pin_p else ("Release",law[0])
            ui.label(text=label+"   "+", ".join(f"{float(x):.3g}" for x in values))
        except ValueError as e:
            warning(ui,e)
        else:
            ui.prop(f,'preview')
            ui.operator('proofmotion.apply',text='Reapply Flight' if f.take else 'Apply Flight',icon='KEY_HLT')
            if f.take or (o.animation_data and o.animation_data.action):
                box=ui.box()
                box.label(text="Stored curves · local check")
                try:
                    msg,ok=report_for(inspect(o,s))
                    if ok:
                        box.label(text=msg,icon='CHECKMARK')
                    else:
                        warning(box,msg)
                        box.label(text="Reapply to fit these settings")
                    box.operator('proofmotion.export',icon='EXPORT')
                except ValueError as e:
                    warning(box,e)
        if f.take:
            ui.operator('proofmotion.restore',icon='LOOP_BACK')


classes=(PM_Flight,PM_OT_demo,PM_OT_start,PM_OT_field,PM_OT_apply,PM_OT_restore,PM_OT_export,PM_PT_flight)
_handle=None

def register():
    global _handle
    for cls in classes:
        bpy.utils.register_class(cls)
    bpy.types.Object.pm_flight=PointerProperty(type=PM_Flight)
    if not bpy.app.background:
        _handle=bpy.types.SpaceView3D.draw_handler_add(preview,(),'WINDOW','POST_VIEW')

def unregister():
    global _handle
    if _handle is not None:
        bpy.types.SpaceView3D.draw_handler_remove(_handle,'WINDOW')
        _handle=None
    del bpy.types.Object.pm_flight
    for cls in reversed(classes):
        bpy.utils.unregister_class(cls)
