# ProofMotion

A Lean 4 library and command-line engine for exact 3D geometry, motion under constant acceleration, and checking animation against a stated model. Version 0.1.0.

![Four silver beads follow one circle while the cyan bead follows a second, larger circle.](docs/profile.jpg)

*The Broken Circle*, 48.20 seconds. The two circles follow the projected bead positions. The starts, field, cuts and stop conditions are in [BrokenCircle](BrokenCircle/Setup.lean). The reusable engine lives in [ProofMotion](ProofMotion.lean) and imports no film data.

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

ProofMotion is released under the [MIT license](LICENSE). The included [ProofMesh](ProofMesh.lean) modules retain their [original MIT notice](ProofMesh/LICENSE). Mathlib and other external dependencies retain their respective licenses.
