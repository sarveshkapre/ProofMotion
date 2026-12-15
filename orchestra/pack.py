"""Pack a take-specific PCM soundtrack into each Blender scene."""
import bpy
from pathlib import Path
scenes=sorted(bpy.data.scenes,key=lambda s:s.name)
assert len(scenes)==5
for i,s in enumerate(scenes):
    editor=s.sequence_editor_create()
    source=f"//build/take{i}.wav"
    audio=editor.strips.new_sound('Chimes',source,1,0)
    audio.sound.pack()
    assert audio.sound.packed_file
    audio.sound.filepath=f"//take{i}.wav"
    assert audio.frame_final_duration==s.frame_end
    s.sync_mode='AUDIO_SYNC'
    s.render.use_sequencer=False
    s.frame_set(1)
bpy.context.window.scene=scenes[0]
bpy.context.preferences.filepaths.save_version=0
bpy.ops.wm.save_as_mainfile(filepath=str(Path.cwd()/'The-Impossible-Orchestra.blend'),relative_remap=False,compress=False)
