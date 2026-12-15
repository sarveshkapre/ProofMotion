# The Broken Circle

*96 seconds, 30 fps, original stereo score. Sound on for the race at 1:10.*

![The edited race in profile at 48.20 seconds](profile.jpg)

Five frictionless sliders start on one circle. A small change to one of the five guides makes the shortest route finish last. The distance left at the instant the other four stop is also the exact correction needed to put the fifth back in time.

## Watch for these moments

| Film time | What to look or listen for |
|---|---|
| 0:04–0:16 | The original starts share a profile circle. At 0:13 the five notes sound together. |
| 0:19 | The cyan start moves 5 cm outward at the same height. Only this guide changes. |
| 0:28–0:39 | The release is simultaneous again. The shortest guide is shallower and gets less acceleration along its length. |
| 0:39–0:55 | Four centers trace the small gold circle as it contracts. The cyan center belongs to another. Watch the distance between their radii. |
| 0:58 | Four arrive. The entire physical clock pauses for four film seconds. The cyan slider still has 87.82 mm to travel. |
| 1:02–1:04 | Motion resumes from the same state. The fifth note arrives near 1:03.509. |
| 1:10 | At real speed the impacts are less than one video frame apart. The two attacks are separated by 1,542 audio samples. |
| 1:20 | Shorten the edited guide without changing its slope. The start comes down by the previously measured remainder. |
| 1:24–1:32 | Same acceleration along this new slope, same start time for all five, one chord at 1:30. |

[English descriptive captions](The-Broken-Circle.en.vtt) are optional. There is no spoken dialogue. In the [Blender timeline](BLENDER.md) add one to each zero-based video frame number.

## The geometry that made the film

Let x be the horizontal offset from a stop and h the starting height above it. The length L obeys L² = x² + h². Gravity has magnitude g = 9.81 m/s² and points down. Its component along the guide is gh/L. A release from rest therefore has

~~~text
T² = 2L²/(gh) = 2(x² + h²)/(gh).
~~~

Rewrite this as x² + (h − R)² = R² with R = gT²/4. Equal finish times put the starts on a circle tangent to the ground. The guides are in separate parallel planes. From the side they share a projected stop. Their physical endpoints are 28 cm apart in depth. They never collide with one another.

At elapsed time t before the catch, the remaining vector to the stop is the initial vector times 1 − t²/T². The corresponding circle radius is R − gt²/4. Both radii lose exactly the same amount until the smaller one reaches zero. The more general [Lean theorem](../ProofMotion/Isochrony.lean) works in 3D for arbitrary uniform gravity. The equal-time locus is a sphere relative to each slider’s own stop.

| Quantity | Original | Moved outward | Repaired |
|---|---:|---:|---:|
| First start x in metres | −4/5 | −17/20 | −272/353 |
| First start h in metres | 2/5 | 2/5 | 128/353 |
| Radius at release in metres | 1 | 353/320 | 1 |
| First guide T² in seconds² | 400/981 | 1765/3924 | 400/981 |
| First arrival in ms | 638.55086 | 670.66842 | 638.55086 |

The four unchanged guides keep the original arrival. The two radii differ by 33/320 m, or 10.3125 cm, while both circles are shrinking. The delay is √(1765/3924) − √(400/981) seconds. The remaining distance at the first finish is √(1089/141200) m, approximately 87.82064 mm. These are three different measurements.

### Why the correction works

Keep the slope and stop fixed. Let E be the desired squared time and F the current squared time. A slider moving under the same projected acceleration can cover E/F times the old length by the desired finish. Hence the new start must be that fraction of the old vector from the stop. The remaining fraction 1 − E/F is precisely the missing distance in the freeze. Move the start that far toward the stop. The new start is different from both previous starts. [The solver](../ProofMotion/DesignProof.lean) proves the identity and uniqueness under its stated conditions. [The repair proof](../BrokenCircle/Repair.lean) checks the actual geometry and the resulting tie.

### The physical assumptions

Each slider is constrained to translate frictionlessly along a fixed straight guide. Gravity is uniform. There is no drag or rotation. A perfectly inelastic catch absorbs the slider’s motion at the endpoint and holds it there. The 61 mm outer radius, 11 mm bore radius and 60 mm half-length obey 11² + 60² = 61² in square millimetres. The 9 mm rail clears the bore. The 22 mm collar catches the rim. [The assembly proof](../BrokenCircle/Theatre.lean) concerns the ideal solids, including the moment of contact. The geometric constraint is prescribed. The film does not simulate elastic deformation, sound propagation or the internal mechanics of the catch.

## Reproduce the release

The repository includes the renderer, scene generator, proofs, movement records and measurement reports. Generate the editable Blender scene and movies locally. The full film renderer targets macOS with Apple Metal, a C++17 compiler, Blender 5.3 and FFmpeg with libx264 and libx265. Typography uses the system’s Baskerville, Bodoni 72 and Avenir Next collections. Fonts and third-party runtimes are separate. The media scripts were exercised with Python 3.12, [these library versions](../requirements-film.txt) and FFmpeg 8.0.1. The Lean engine and track proof can be used without the movie toolchain.

Run from a local non-synced working copy. Supply the actual local executables. The rebuild regenerates files inside `build/`, including two full encodes. It may take considerable time. A different GPU, font library or encoder may change pixel values and file digests.

~~~sh
export BLENDER=/Applications/Blender.app/Contents/MacOS/Blender
export PYTHON_MEDIA=python3
bash film/rebuild.sh
~~~

The [rebuild script](../film/rebuild.sh) runs the following stages.

1. Lean emits [the exact setup](../BrokenCircle/Setup.lean) and [13 timed clips](../BrokenCircle/Cut.lean). [motion.py](../film/motion.py) queries the engine and checks the rational results against an independent calculation.
2. [scene.py](../film/scene.py) builds, saves, reopens and evaluates the Blender scene. [replay_tape.py](../tools/replay_tape.py) reconstitutes a proof from selected fields of the resulting 68-float records. See [what is checked](VERIFICATION.md).
3. [cards.py](../film/cards.py) creates original typesetting. [score.py](../film/score.py) synthesizes the score and assigns impacts using the engine’s nearest-sample rule. [Audio.lean](../BrokenCircle/Audio.lean) bounds the event rounding to half an audio sample. The synthesized sound is an artistic mapping of the events.
4. [render.mm](../film/render.mm) dispatches [the Metal renderer](../film/circle.metal) using the recorded camera, geometry and presentation parameters. The 3840 × 2160 image uses 32 samples per pixel and an 8-bit RGBA output. FFmpeg encodes an HEVC 10-bit 4K edition and a downsampled H.264 HD edition. Both carry Rec. 709 tags and the same stereo AAC soundtrack.
5. [audit.py](../film/audit.py) reads the actual encoded media. It checks presentation times, decoded bead outlines when isolated, both diagram rings, the four measurement annotations, text regions and the impacts in the decoded audio. These checks are measurements with stated tolerances.

## Recheck the generated movies

Use NumPy, FFmpeg and ffprobe. After rebuilding, run the following from the repository root.

~~~sh
mkdir -p build
python3 film/audit.py --data build build/export/The-Broken-Circle.mp4 --report build/HD.json
python3 film/audit.py --data build build/export/The-Broken-Circle-4K.mp4 --report build/4K.json
~~~

See [HD results](../artifacts/HD.json) and [4K results](../artifacts/4K.json). Each scan covers all 2,880 presentation timestamps and decodes all 2,880 frames. It measures 7,752 isolated bead disks, 793 frames with gold rings, 472 with cyan rings and 22 text plates. All eight sound templates matched the intended samples after AAC encoding. The real-speed sample separation is 32.125 ms. The continuous prediction is 32.11756 ms.

A direct seek near an HEVC random access point can land on another frame. To sample exactly, seek earlier with `-copyts` and select the desired integer PTS. The full audit decodes sequentially.

### Compare fresh renders with the encoded movie

After generating the camera records and title plates, use [compare.py](../film/compare.py) to render selected frames again. It checks the actual PTS and compares their Rec. 709 luma at native resolution. The default is 13 frames. Use `--frames 1570` for a single-frame check. The comparison requires Metal. It fails on a missing timestamp, extra or incomplete render, mean absolute error ≥ 1.5 or root-mean-square error ≥ 3 in 8-bit luma units.

~~~sh
clang++ -O3 -std=c++17 -framework Metal -framework Foundation -fobjc-arc film/render.mm -o build/render
"$PYTHON_MEDIA" film/compare.py build/export/The-Broken-Circle-4K.mp4 --report build/check-render.json
~~~

To do this without reopening Blender, create `build/`, copy `artifacts/camera.bin` to `build/camera.bin` and run `"$PYTHON_MEDIA" film/cards.py` before the commands above.
