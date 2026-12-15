# Motion Lab

Can a falling ball hit the right poses and still move incorrectly? This example keeps all seven times and heights. It changes only the Bézier handles between them.

| Measurement | Automatic handles | Repaired handles |
|---|---:|---:|
| Spans violating the 1 µm position tolerance | 6 of 6 | 0 of 6 |
| Greatest height error in 6,217 Blender samples | 59.53 cm | 0.37 µm |
| Speed just before first contact | 0 m/s | 6.28 m/s |

The [second example](takes/bank/animation.json) has two pucks, one collision and several rail rebounds. Both submitted paths stay within tolerance. The solver leaves them alone. The examples use AI-assisted animation and separate physical inputs. They illustrate two outcomes of the checker and do not measure the performance of a model.

## Replay without Blender

Run these commands from the repository root using the [project toolchain](../README.md).

~~~sh
lake build MotionLab proofmotion
bash lab/verify.sh
~~~

[solve.py](src/solve.py) derives the motion from [the drop setup](takes/drop/physics.json) and [the table setup](takes/bank/physics.json). It checks the exported control points and recomputes [the patch](artifacts/repair.json) and [the table report](artifacts/bank.json). The script compares those outputs to the saved results and asks Lean to replay the four supplied certificates. The generated files go in `lab/build/`.

## Recreate the Blender comparison

Set `BLENDER` to a Blender 5.3 executable. Run `bash lab/verify.sh blender` from the repository root. Open `lab/build/Hang-Time-Comparison.blend` and inspect the two Z curves in the Graph Editor. Blender 5.3.0 was used for the reference captures. Other versions may produce different controls.

The script authors the original scene, saves and reopens it, measures the error, applies the patch to a copy and reads back both curves. It regenerates the first three certificates below and checks the saved fourth certificate. The tests include bad keyframes, event timing changes and unsupported simultaneous contacts.

## Inspect the evidence

- [Receipts](artifacts/Receipts.lean) checks individual solver calls.
- [Hang Time](artifacts/HangTime.lean) checks the corrected cubic spans and captured samples. Position, velocity and acceleration bounds hold through the free flights. At impact, the incoming and outgoing velocities use separate one-sided limits.
- [Bank Shot](artifacts/BankShot.lean) checks the ideal two-puck schedule and the submitted tracks.
- [Playback](artifacts/Playback.lean) checks four-point observations from a fixed-camera replay. Equally spaced points on a quadratic have zero third difference. A large residual can rule out the proposed motion under the measurement assumptions. A small residual alone cannot establish gravity or motion between frames.

The rendered movie is separate from these inputs. [screen.py](src/screen.py) is an optional measurement tool specific to the original side-by-side layout, stationary camera, ball size and cadence. It needs NumPy, FFmpeg and ffprobe. The proofs take the supplied measurements as inputs. File extraction, drawing and encoding are outside the proof.
