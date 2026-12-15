# ProofMotion

ProofMotion checks 3D geometry and motion against physical laws in Lean 4. It can find a violation between keyframes, show when it happens and calculate a replacement curve.

## Try ProofMotion in Blender

[**Download ProofMotion 0.2.0 for Blender**](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/ProofMotion-0.2.0.zip) · [Installation guide](blender/README.md)

Pick an object, a destination and an arrival frame. ProofMotion previews the flight and writes editable keys. Change gravity to see where the saved animation deviates, then reapply the flight to land on time.

In Blender, open **Edit → Preferences → Get Extensions → Install from Disk** and select the ZIP. Press **N** in the 3D Viewport and choose **ProofMotion → Try a Marble → Apply Flight**. Tested in Blender 5.3 on macOS. The extension runs offline without Lean.

## The Impossible Orchestra

Twelve glass marbles play a melody on brass chimes. Listen to the final chord. Under lunar gravity it breaks apart. Changing the launch velocities brings all twelve notes back on time.

<a href="https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.mp4">
  <picture>
    <source media="(prefers-reduced-motion: reduce)" srcset="orchestra/performance.jpg">
    <img src="docs/media/orchestra.webp" alt="Twelve marbles strike brass chimes on the Moon. Two rows of dots show the score and the measured impacts." width="960">
  </picture>
</a>

**52 seconds** · [HD film](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.mp4) · [4K film](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra-4K.mp4) · [Editable Blender scene](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.blend) · [English captions](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/The-Impossible-Orchestra.en.vtt)

[Repair the first note yourself](orchestra/README.md) or [download the evidence](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/Orchestra-Evidence.zip). Lean checked all 180 location channels from the saved actions. The film uses Blender's motion and a separate Metal rendering pass.

## Between Frames

Both balls hit the plate at the same instant. Watch the one on the left slow to a stop just before impact. The corrected ball on the right arrives at **6.28 m/s**.

<a href="https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/Between-Frames.mp4">
  <picture>
    <source media="(prefers-reduced-motion: reduce)" srcset="docs/media/between-frames.jpg">
    <img src="docs/media/between-frames.webp" alt="Two red balls bounce over brass plates. Height graphs compare Blender’s automatic easing on the left with corrected free fall on the right." width="960">
  </picture>
</a>

**47 seconds** · [Download HD](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/Between-Frames.mp4) · [Download 4K](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/Between-Frames-4K.mp4) · [English captions](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/Between-Frames.en.vtt) · [Replay the checks](lab/README.md)

An AI supplied seven poses. Blender’s default curves connected them. ProofMotion kept every keyframe and changed only the Bézier handles. Across 6,217 Blender samples, the largest height error fell from **59.53 cm to 0.37 µm**. The film ends with a second animation that passed without edits.

## The Broken Circle

Five beads race down five slopes. Move one starting point by just **5 cm** and the shortest track finishes last.

<a href="https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/The-Broken-Circle.mp4">
  <picture>
    <source media="(prefers-reduced-motion: reduce)" srcset="docs/profile.jpg">
    <img src="docs/media/broken-circle.webp" alt="Four silver beads trace a shrinking gold circle. A cyan bead follows a larger circle and reaches its stop later." width="960">
  </picture>
</a>

**96 seconds** · [Download HD](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/The-Broken-Circle.mp4) · [Download 4K](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/The-Broken-Circle-4K.mp4) · [English captions](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.1.0/The-Broken-Circle.en.vtt) · [Explore the geometry](docs/FILM.md)

At 1:10, listen for the fifth note. The [inverse solver](ProofMotion/DesignProof.lean) restores the tie by moving the cyan bead along its new rail. Try the same change in the Playground.

## Try the Playground

[Download the offline Playground](https://github.com/sarveshkapre/ProofMotion/raw/refs/heads/main/playground/public/index.html) or open [playground/public/index.html](playground/public/index.html) from a checkout. Save the file as HTML and open it in a modern browser. All data and graphics are embedded. No server or installation is needed.

Press **Play** to race the beads. Move the blue bead, then choose **Make it a tie**. Switch to **The Collision Between Frames** and compare **Touch** with **Frame 3**. The page uses precomputed results and JavaScript for display. The [Playground guide](playground/README.md) explains how to reproduce the results in Lean.

## Check a motion curve

Use Git, Python 3.11 or newer and Lean with Lake. The project pins Lean 4.15.0 and Mathlib in [lake-manifest.json](lake-manifest.json). The first build needs network access to fetch missing dependencies or a matching local cache. Allow extra time for Mathlib.

~~~sh
git clone https://github.com/sarveshkapre/ProofMotion.git
cd ProofMotion
lake build
python3 pm.py run examples/eased.json
python3 pm.py run examples/physical.json
python3 pm.py replay artifacts/eased.receipt.json --against examples/eased.json --kernel
~~~

The first curve returns `violated` and gives a time and error. The second returns `certified` under the specified tolerance. The last command asks Lean to check the first verdict. A successful replay can confirm a violation. An `unresolved` verdict leaves the question open.

To import the library from another local Lean package, put `require ProofMotion from "../ProofMotion"` in its Lake file and `import ProofMotion` in a Lean module. Use the same toolchain. There is no Blender, Metal, or Python dependency in the Lean library.

## Three experiments

**1. Change one start.** Run [control](examples/control.json), [changed](examples/changed.json) and [restored](examples/restored.json). Gravity, the five stops and the release rule stay fixed. One horizontal edit of 50 mm makes the shortest path finish 32.11756 ms late. The inverse solver moves the start 87.82064 mm along the new slope and restores the tie. [See how the film works](docs/FILM.md).

**2. Find the touch every rational frame misses.** In [graze.json](examples/graze.json) the squared separation minus the squared sum of radii equals \((2t^2-1)^2\). Its sole zero at nonnegative time is \(\sqrt{1/2}\). [Lean proves](examples/Graze.lean) that no rational time is a contact. The `isolate` operation brackets the first touch in less than a picosecond on this one-second example.

**3. Check the space between two keys.** The two objects in the [Blender example](examples/Keyframes.py) have identical end heights one frame apart. The eased curve misses the physical law by 1.36249 mm at the midpoint. The corrected controls satisfy the position tolerance at every real time in the span. [Try the Blender workflow](docs/BLENDER.md).

```sh
python3 pm.py run examples/eased.json
python3 pm.py run examples/physical.json
python3 pm.py run examples/drop.json
```

## Use it on a new scene

- [API reference](docs/API.md) describes all 17 operations, units, output interpretation, proof limits and command examples.
- [Blender and binary tracks](docs/BLENDER.md) shows how to author a scene, export existing Bézier handles and replay a separate 3D example.
- [Verification](docs/VERIFICATION.md) describes the theorem audit, tests, model assumptions, finite data and trust boundaries.
- [Film production](docs/FILM.md) gives a shot guide, exact derivation, reproduction instructions and decoded media checks.

```sh
bash tools/verify.sh --quick
bash tools/verify.sh --full
```

Either mode runs the core tests. Full mode adds kernel checks for specific answers and the recorded film trajectory. Set `BLENDER` to a Blender 5.3 executable to regenerate the scenes and compare their measurements. No GPU or film download is required for the proof checks.

## Repair an animation

The [Motion Lab](lab/README.md) includes a bouncing ball and a two-puck collision. The ball hits all seven intended poses, yet the easing makes it stop at the floor. The solver changes six pairs of Bézier handles, preserves the original poses and accepts both puck trajectories unchanged. Run the following from the repository root.

~~~sh
lake build MotionLab proofmotion
bash lab/verify.sh
~~~

## Scope

The verified results concern specified ideal models, exact rational decisions, and stated bounds for supplied finite data. Continuous collision checks and sampled track checks are separate. Arbitrary Blender files, all rendered pixels, general rotating rigid bodies, fluids, friction, deformable objects and many-body collision response lie outside this release. An `unresolved` result carries no safety guarantee.

## License

The ProofMotion engine is released under the [MIT license](LICENSE). The Blender extension in `blender/proofmotion` is [GPL-3.0-or-later](blender/proofmotion/COPYING.txt). The included [ProofMesh](ProofMesh.lean) modules retain their [original MIT notice](ProofMesh/LICENSE). Mathlib and other external dependencies retain their respective licenses.
