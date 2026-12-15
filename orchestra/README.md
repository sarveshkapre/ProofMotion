# The Impossible Orchestra

Twelve marbles play a melody on brass chimes above a reflecting pool. Each chime sounds on the first measured arrival of its marble. Listen to the last three notes. The chord breaks apart on the Moon and comes back together when the launch velocities change.

[HD film](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.mp4) · [4K film](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra-4K.mp4) · [Editable Blender scene](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.blend) · [English captions](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.en.vtt)

![The instrument during the retuned Moon performance](performance.jpg)

## Play the instrument

Open **The-Impossible-Orchestra.blend** in Blender 5.3. Use the scene selector at the top to choose a take. Press Space to hear its packed soundtrack. The file contains native geometry, editable location curves, cameras, lights and markers. Playback works without the extension. The finished film adds its own camera moves, glass, reflections, light flares, typography and score graphics in Metal.

| Film time | Scene | What changes |
| --- | --- | --- |
| 00:04.5 | Earth | All twelve drop from rest on schedule |
| 00:12.5 | Moon, unchanged | The same heights and release times put all twelve behind the beat |
| 00:24.5 | Moon, retuned | Downward launch velocities restore the chord |
| 00:32.5 | Mars | A different set of velocities preserves the same score |
| 00:40.5 | Double gravity | Upward launches buy the time needed to hit the same beats |

**Try the first repair yourself.** Install [the extension](../blender/README.md) and open a copy of scene 02. Select **2 · Marble 01**. In the ProofMotion sidebar, keep release frame 26, change arrival frame 154 to 78, turn off **Lock velocity** and enable **Lock release**. Click **Reapply Flight**. At frame 78 the marble now touches its chime. Scene 03 shows the complete retuning. The packed soundtrack and markers are fixed recordings of the original takes. Edits to a flight do not automatically rescore them.

## Why the timing changes

For a flight of duration T, the launch velocity is the displacement divided by T minus half the acceleration times T. Under a weaker downward field the marbles need a downward push. Under twice Earth gravity they must initially travel up.

The score uses 60 frames per second. Three Earth flight lengths of 26, 39 and 52 frames become 64, 96 and 128 frames in the unchanged Moon take. The nominal lunar field was chosen as 9.81 × (13/32)² m/s², displayed as 1.62. This makes the ratio exact in the design. Blender stores the scene values at floating-point precision. The Moon preset in the extension uses the rounded 1.62. Tube pitches, acoustics and water are artistic choices. The scene represents a musical instrument under different uniform accelerations.

## Evidence

[Download the Lean proofs, motion data and media checks](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/Orchestra-Evidence.zip).

- [Measured tracks](evidence/measured.json) cover 29,580 object-frame observations from five reopened scenes. Each marker in the soundtrack comes from the first sampled centre within 10 micrometres of the catch plane. The largest sample error was 1.540 micrometres.
- [Stored controls](evidence/curves.json) give 60 flights × 3 axes. The largest continuous bound on the ideal cubic channels was 1.158 micrometres per axis, rounded up. This is separate from Blender's sampled evaluation. The [inverse theorems](../ProofMotion/Target.lean) cover fixed-time targeting and first arrival from above under downward acceleration.
- The shots use saved Blender positions. The stereo track uses measured contact frames. Both MP4s were decoded in full. The verifier compares presentation timestamps, flash onset at each projected rim and audio correlation near all 60 attacks. The visual and sound checks are measurements. Lean covers the mathematical laws and exported cubic controls. It does not verify the renderer, the audio, the physical material response or the video pixels.

From a built checkout, replay the stored motions with no Blender or GPU.

~~~sh
python3 blender/replay.py orchestra/evidence/curves.json --out build/orchestra
~~~

## Reproduce

The editable scene and proof checks are independent of the film renderer. Use a disposable Blender 5.3 profile with the ZIP enabled in the local default extension repository. Run from the `orchestra` directory outside cloud sync. Set `BLENDER` to the executable. The scripts create or replace only their named outputs. The production Python environment used NumPy and Pillow.

~~~sh
"$BLENDER" -b --offline-mode --disable-autoexec --python-exit-code 1 --python build_scene.py
"$BLENDER" -b --offline-mode --disable-autoexec --python-exit-code 1 Orchestra.blend --python read_scene.py
python3 music.py
"$BLENDER" -b --offline-mode --disable-autoexec --python-exit-code 1 Orchestra.blend --python pack.py
"$BLENDER" -b --offline-mode --disable-autoexec --python-exit-code 1 The-Impossible-Orchestra.blend --python read_scene.py
~~~

The final lighting and titles require macOS, Metal, Apple's Baskerville and Avenir Next fonts, FFmpeg with VideoToolbox and libx264, and a C++17 compiler.

~~~sh
python3 cut.py
clang++ -std=c++17 -O3 -fobjc-arc -framework Foundation -framework Metal render.mm -o build/render
bash render.sh
bash mux.sh
python3 verify_media.py
~~~

To change the music, edit the MIDI pitches and beat frames in [score.py](score.py) and regenerate the scenes, measurements and audio together. Keep the three flight lengths for the frame-aligned lunar comparison.
