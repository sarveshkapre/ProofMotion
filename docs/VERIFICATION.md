# What the proofs establish

ProofMotion 0.1.0 has four distinct layers of evidence. A theorem concerns a mathematical model and specific definitions. Passing a proof for a recording also requires presenting the right numeric data. The movie itself is tested by decoding it.

| Layer | Check | Boundary |
|---|---|---|
| Model | Lean proves properties for all allowed inputs or times under explicit hypotheses. | The selected mechanics are idealized. |
| Executable answer | The native Lean program evaluates exact rational functions. A receipt can be re-expressed as a Lean statement and reduced in the kernel. | The command-line parser, compiler, operating system and correspondence between intent and input are outside these theorems. |
| Recording | A Blender file is reopened. Extracted binary32 words are packed into finite Lean data. The kernel checks a bound for each recorded center, start and radius, for every clip. | File provenance, Blender evaluation, field extraction and conversion to a proposition require separate scrutiny. |
| Film | The final audio and video streams are decoded, timed and measured. | A successful scan is empirical evidence. There is no proof of every rendered pixel, light interaction, audio waveform or codec. |

## Run the checks

Use a fresh non-synced copy, the toolchain in [lean-toolchain](../lean-toolchain) and packages pinned by [lake-manifest.json](../lake-manifest.json). The release uses Lean 4.15.0 and the Mathlib 4.15.0 patch 1 revision. The source archive excludes third-party build caches. For offline use, supply the reviewed matching package directories under `.lake/packages`. A new machine without those dependencies requires a separate dependency setup. On recent macOS versions the two native targets select Apple’s linker for compatibility with dyld.

~~~sh
bash tools/verify.sh --quick
bash tools/verify.sh --full
~~~

Choose one mode. Full mode includes the quick checks.

- **Quick** builds the project libraries, the native evaluator and the film emitter. It audits theorem dependencies, runs the Python tests and three standalone Lean examples, regenerates the exact film schedule, compares reference receipts and the tilted track, regenerates the recording theorem source and checks it byte for byte.
- **Full** additionally invokes the kernel on 30 example receipts across all 17 operations, two deliberate failures, selected saved receipts, an unrelated track and all three recording theorems. Budget several minutes for the complete recording. With `BLENDER` set to a Blender 5.3 executable, either mode regenerates and reopens the scene and compares all camera bytes, then regenerates the two-key scene and compares the exported control points.
- The [film checks](FILM.md) operate on locally generated MP4 files. They require FFmpeg and NumPy. They are independent of the verification modes above.

To focus on the full recording after building the project, run the following.

~~~sh
lake build ProofMotion BrokenCircle proofmotion emit
python3 tools/replay_tape.py --input artifacts/camera.bin
cmp artifacts/Recording.lean build/Recording.lean
~~~

## Proof map

The engine can be imported without BrokenCircle. Most geometry and motion have a rational executable definition and a separate statement about real numbers.

| Subject | Entry points to inspect |
|---|---|
| Distance, intersections, pose | [Geometry](../ProofMotion/Geometry.lean) proves the segment minimum over real parameters. [Ray](../ProofMotion/Ray.lean) proves the transverse hit decision and handles zero determinant separately. [Transforms](../ProofMotion/Transforms.lean) proves distance invariance and commutation with sampling and free flight. |
| Triangle surfaces | [Surface](../ProofMotion/Mesh.lean) connects inspection and translation under a valid guide to the supplied ProofMesh algorithms. Read `inspect_iff`, `sweep_decision`, `evidence_clear` and `evidence_contact`. The surfaces translate with no rotation. The closeness test is per axis. |
| Mechanics | [Dynamics](../ProofMotion/Dynamics.lean) proves that the constant-field path solves the componentwise equations, is unique for its initial conditions and conserves mechanical energy. Constrained acceleration is a projection. Capture is a separate terminal law. |
| Continuous guide clearance | [Continuous](../ProofMotion/Continuous.lean) proves `System.safe_iff`. Before the earlier catch and between catches, relative position is affine in t². Each interval has an exact minimum. After both catches it is constant. [First](../ProofMotion/First.lean) proves earliest contact, including contacts after one slider stops. |
| Timing and inverse design | [Isochrony](../ProofMotion/Isochrony.lean) proves the sphere and contracting circle identities. [DesignProof](../ProofMotion/DesignProof.lean) proves the solved start preserves acceleration, reaches the requested time and is unique under its hypotheses. [Clock](../ProofMotion/Clock.lean) and [GridProof](../ProofMotion/GridProof.lean) connect analytic time to exact samples and event rounding. |
| Free-body response | [Impact](../ProofMotion/Impact.lean) gives momentum, normal restitution, tangential preservation, energy loss and elasticity. [Bounce](../ProofMotion/Bounce.lean) connects a checked contact to first approach, nonpenetration after impact and angular momentum at impact. |
| Independent accelerations | [ArcProof](../ProofMotion/ArcProof.lean) proves subdivision sound. [Factor](../ProofMotion/Factor.lean) and [IsolateProof](../ProofMotion/IsolateProof.lean) prove first-contact brackets and no earlier contact. Factor suggestions are checked by exact multiplication. No completeness claim is made at finite search budgets. |
| Bézier animation | [Channel](../ProofMotion/Channel.lean) proves an ordered time map is bijective and the ideal controls reproduce the physical law. [CubicProof](../ProofMotion/CubicProof.lean) bounds all real times with seven degree-six Bernstein coefficients. See `Cubic.at_every_time`. |
| Captured data | [Tape](../ProofMotion/Tape.lean), [Packed](../ProofMotion/Packed.lean) and [Reel](../ProofMotion/Reel.lean) connect packed integer checks to exact coordinates on a verified clock. [Observation](../ProofMotion/Observation.lean) lifts these inequalities to derived geometric statements. |

## What passed

[Audit.lean](../tools/Audit.lean) traverses the dependencies of every theorem entry in the imported project modules, including private and generated entries. The audit writes `build/axioms.log` and covers 79 modules from ProofMotion, the included ProofMesh subset, BrokenCircle and MotionLab. The only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`. The recording and standalone examples have separate checks. The audit is about proof dependencies. The public JSON client, native executable and file parsers are ordinary software.

The [33 core tests](../tests) include 336 independent exact closest-approach comparisons, 96 one-dimensional accelerated contact cases checked against quadratic roots and 32 random cubic spans sampled at 49 parameters apiece. These are regression checks. General claims rest on the theorems above.

- [Receipt checks](../tools/check_receipts.py) exercise successful, unsafe, inconclusive and rejected-result cases. `checked` ties the data to definitions. `continuous` gives the associated mathematical statement. The latter depends on the operation and verdict.
- [Negative controls](../tools/check_negative.py) bypass ordinary host checks and submit false claims to Lean. One labels a crossing safe, while a separate theorem proves the safety bit false. The other changes one height in the tilted track to 2 m. Both attempted proofs fail. [TapeChecks](../examples/TapeChecks.lean) also tests a changed clock, stale track, extra and missing centers, nonfinite words, signed zero, a subnormal and rows in the wrong order.
- [Graze](../examples/Graze.lean) proves an isolated contact at an irrational instant. The accelerated center is (2t² − 1, 1, 0) relative to a fixed center, with total radius 1. The squared gap is (2t² − 1)². No nonnegative rational time gives contact. A rational sample grid of any finite rate misses this event. The [40-bit bracket](../artifacts/graze.receipt.json) encloses it within 2⁻⁴⁰ seconds.
- [A separate Lean consumer](API.md#import-the-engine-in-a-separate-lean-project) imports the library and proves clearance and timing for its own setup in a different gravity direction.

## How the film is tied to recorded numbers

[Recording.lean](../artifacts/Recording.lean) is generated from [camera.bin](../artifacts/camera.bin), a 783,360-byte little-endian recording with 272 bytes per frame. [The extractor](../tools/replay_tape.py) takes five 12-byte center triples starting at offset 64 with stride 16, five marker triples from offset 144 with stride 16, and radii at offsets 60 and 232. Each radius becomes the z coordinate of a mathematical indicator with a fixed channel identifier. The indicators are readouts. They are separate from the physical sliders. Unused presentation fields do not acquire a Lean guarantee.

Each packed row has an end marker, so omitted or trailing zero positions are detected. The proof checks exact binary32 interpretations against a rational tolerance. The optimized path checks its integer clock and tracks against the intended scene before accepting any data. Consecutive chunks must start at the next clock index. Constant runs can share one checked row when the clock is stationary. [The three conclusions](../artifacts/Recording.lean) are as follows.

1. `FilmProof.complete` covers the entire [cut](../BrokenCircle/Cut.lean) with 14,400 XYZ center observations, 14,400 XYZ release observations and 5,760 measured radius values. Every selected component is within 10⁻⁷ m of its prescribed value.
2. `FilmProof.counts` checks 2,880 rows for each of the three streams.
3. `FilmProof.projected` relates the recorded x,z centers to the recorded radii. Their radial mismatch is bounded by 4 × 10⁻⁷ m, including clamped zero radii. It is a world-space profile bound before camera projection and rasterization.

[Profile](../BrokenCircle/Profile.lean) also proves at least 0.2799998 m depth separation between lanes under any common linear interpolation of two admissible rows. This says nothing about the accuracy of the interpolated acceleration. The separate [channel experiment](BLENDER.md) shows exactly why checking endpoints alone is inadequate.

The [Motion Lab guide](../lab/README.md) describes the separate curve and collision checks. The [Playground guide](../playground/README.md) explains the interactive examples and their limits.
