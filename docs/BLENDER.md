# From a Blender scene to a checkable claim

For the installable sidebar and a guided first flight, see [ProofMotion for Blender](../blender/README.md).

There are two ways to connect animation to a model. Use **a track** for exact presentation instants. Use **a channel** for motion between keys. Both workflows save and reopen a file. Neither depends on the five-bead film.

## Inspect the film

With `BLENDER` set to your Blender 5.3 executable, generate the scene locally from the repository root.

~~~sh
lake build ProofMotion BrokenCircle proofmotion emit
python3 film/motion.py
bash tools/blender.sh film/scene.py
~~~

Open `build/The-Broken-Circle.blend` in Blender 5.3. View the active camera, switch to Material Color in solid view and scrub the timeline. The scene opens near the two-circle reveal. The center paths, drilled slider meshes, guide rails, ferrules, radius indicators and camera are editable. The finished MP4 adds a separate Metal lighting and diagram pass, typography and an original score.

| Blender frame | Event |
|---:|---|
| 241 | Control release |
| 391 | All five arrive together |
| 571 | Horizontal edit |
| 841 | Slow release on edited setup |
| 1741 | Four at rest, hold begins |
| 1861 | Resume from exactly the same state |
| 1907 | First displayed frame with all five stopped |
| 2101 | Real-speed release |
| 2121 and 2122 | Four, then five |
| 2401 | Solved start |
| 2521 | Repaired release |
| 2701 | Restored tie |

Blender index 1 is recording index 0. Integer-frame keys use constant interpolation. This is a sampled presentation of analytic motion. Evaluating a time between frames with default smoothing or retiming the clip may change the motion.

## Make a different scene

Set `BLENDER` to a local Blender 5.3 executable. The example path is the standard macOS installation. From a non-synced project root with the pinned dependencies available, run the following with new output names.

~~~sh
export BLENDER=/Applications/Blender.app/Contents/MacOS/Blender
lake build
python3 tools/track.py blend examples/tilted.json build/demo.f32 \
  --scene build/demo.blend --fps 60 --theorem build/Demo.lean --kernel
python3 tools/track.py verify examples/tilted.json build/demo.f32 --kernel
~~~

[tilted.json](../examples/tilted.json) uses three guides, unrelated endpoints and a field with all three components nonzero. The scene is saved and reopened. Centers are read from evaluated world transforms at 61 successive frames. [The captured result](../artifacts/tilted.json) has maximum coordinate error 5.892 × 10⁻⁸ m. The [standalone proof](../artifacts/Tilted.lean) checks clearance for all physical times plus the recorded samples and count. For another animation, edit the JSON and replay against the intended new request. Presentation fps is a display choice. The request’s clock governs the physical time.

### Another renderer

~~~sh
python3 tools/track.py sample examples/tilted.json build/reference.f32
python3 tools/track.py verify examples/tilted.json artifacts/tilted.f32 --kernel
~~~

Export one little-endian binary32 XYZ triple per guide per frame. Put frames in increasing index order and bodies in the exact request order. Use no header or padding. The file length in bytes must equal 12 × count × guide count. Re-extract the actual renderer transforms instead of sending the reference track back as evidence. The film’s enriched 68-float camera record is a different format.

The default `--precision 10000000` means coordinate error ≤ 10⁻⁷ world units. It is an absolute limit of 1/N, with 1 ≤ N ≤ 10¹². Large coordinate magnitudes may need a better local origin. The validator checks size, finiteness, exact rational error for each binary32 word and continuous clearance of the ideal guides. With `--kernel` it also builds and checks a proof for the packed numbers. The validator cannot identify where someone obtained a supplied file.

## Catch wrong motion between two correct frames

Run the commands below to generate `build/Keyframes.blend` and open it in Blender. Eased and Physical have the same two endpoint heights. Both channels start at frame 1 and end at frame 2. Inspect the Z curves in the Graph Editor. The falling ball starts at 0.8 m with zero velocity and acceleration −9.81 m/s². Eased flattens the last handle. Half a frame in, the object is already **1.36249 mm too low**.

| Channel | Exact result for the stored cubic | Blender readback at 33 instants |
|---|---|---|
| Eased | A violation occurs at 1/60 s. Signed error −14286777/10485760000 m. | Largest measured error about 1.614 mm |
| Physical | The uniform bound is 1/83886080 m, about 11.92 nm, below the 100 nm budget. | Largest measured error about 47.68 nm |

The bound covers the mathematical curve represented by the saved controls. Blender’s numerical evaluation additionally solves for the parameter and rounds intermediate results. The difference between 11.92 and 47.68 nm illustrates why we test the application separately.

~~~sh
mkdir -p build
python3 pm.py run examples/drop.json >build/drop.solution.json
bash tools/blender.sh examples/Keyframes.py
python3 pm.py run build/eased.json
python3 pm.py run build/physical.json
python3 pm.py replay artifacts/eased.receipt.json --against build/eased.json --kernel
python3 pm.py replay artifacts/physical.receipt.json --against build/physical.json --kernel
~~~

Given a positive duration T, starting position x₀ and velocity v₀, compute x₁ and v₁ under the stated acceleration. Use the four control points (0,x₀), (T/3,x₀ + Tv₀/3), (2T/3,x₁ − Tv₁/3) and (T,x₁). The result gives an exact quadratic in physical time. A saved Blender handle may round. Check again after saving.

## Export a span you own

See [Keyframes.py](../examples/Keyframes.py) and [fcurve.py](../tools/fcurve.py). In a trusted scene with the project root on Blender Python’s module path, select an object with an unparented, unconstrained, unmodified Bézier location channel and a single action, slot, layer and strip. No drivers, NLA or modifiers. Confirm the channel represents the chosen world coordinate directly. Exclude delta transforms, time remapping, animation mixing and unit conversions unless handled separately. Supply the physical law at the first key independently.

~~~python
import bpy, json
from fractions import Fraction as F
from tools.fcurve import channels, request

scene = bpy.context.scene
obj = scene.objects["Physical"]
curve = next(c for c in channels(obj)
             if c.data_path == "location" and c.array_index == 2)
fps = F(scene.render.fps) / F.from_float(scene.render.fps_base)
span = request(curve, 0, fps=fps, position="4/5", velocity=0,
               acceleration="-981/100", tolerance="1/10000000")
print(json.dumps(span, indent=2))
~~~

Use the printed object as input to `pm.py seal`. Each span uses local seconds. Its time handles must be ordered between the two keys. The checker proves coverage and an error bound in time even for unevenly spaced handles. A wide coefficient bound with no concrete violating witness yields `unresolved`. A single-span check makes no assertion about derivatives across a join, unrelated axes, the rest of an action, or a composited movie.
