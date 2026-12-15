# ProofMotion for Blender

Pick an arrival point and a frame. ProofMotion draws the flight, solves for the missing launch conditions and writes editable Bézier keys. It checks the motion between keys every time the panel refreshes. The extension runs offline without Lean, pip, an account or a server.

[**Download ProofMotion 0.2.0 for Blender**](https://github.com/sarveshkapre/ProofMotion/releases/download/v0.2.0/ProofMotion-0.2.0.zip) · [All release files](https://github.com/sarveshkapre/ProofMotion/releases/tag/v0.2.0)

## First flight

1. In Blender, open **Edit → Preferences → Get Extensions**. Open the menu at the top right, choose **Install from Disk** and pick `ProofMotion-0.2.0.zip` without extracting it. Make sure ProofMotion is enabled under **Add-ons**.
2. Move the pointer over the 3D Viewport. Press **N** and choose **ProofMotion → Try a Marble**. If the selected object already has a flight, deselect it first.
3. The cyan curve shows the proposed path. The gold rings mark equal time intervals. Click **Apply Flight** and scrub the first second. You can hide the preview by turning off either the checkbox or viewport overlays.
4. Click **Moon**. This changes gravity for the whole scene. The curve updates immediately. The stored animation still follows Earth gravity, so the panel flags Z. Click **Reapply Flight** and scrub again. The marble still lands at the same place and frame.
5. Move the **Arrival** empty and reselect the marble to try a different target. **Restore Original** returns the previous action or static position. Use Undo to go back one edit.

![Live arc and stored curve check in Blender](flight.png)

## Animate an object you already have

In Object Mode, select an unparented object and go to the release frame. Choose **Use Current Position**. Choose a stationary target object or enter destination coordinates. Set the arrival frame. Enter coordinates in metres and velocities in metres per second. The target refers to the object's **origin**. For a ball resting on a floor, put its centre one radius above the floor.

| What you lock | What ProofMotion computes |
| --- | --- |
| Release position | The unique velocity that hits the target on time |
| Velocity | The required release point. Set all three components to zero for a drop |
| Both | A flight only if the two locks are exactly consistent |
| Neither | Choose a lock first. There are many solutions |

Each application activates a fresh location action. The original single-slot action stays available through **Restore Original**, including after saving and reopening with the extension enabled. Other channels on the original action are inactive while the flight is attached. Reapply replaces the working flight. Save a copy of any manual edits you want to keep. Each span holds at its endpoints outside the release and arrival frames.

The presets set scene gravity down the Z axis. You can enter a custom vector. Gravity, FPS and unit settings are shared across the scene. Changing them does not rewrite other objects. Check and reapply affected flights. The demo changes the current scene only when you explicitly add objects or change settings.

## Read the check

- **At most … mm per axis** gives a conservative ceiling for the largest coordinate error over the whole cubic, relative to the selected constant-acceleration flight. The tolerance is per coordinate.
- **Violated** means the checker found an actual counterexample. A changed target, different gravity or a hand-edited handle can cause this.
- **Unresolved** means the bound was too wide to prove the tolerance and the probes found no counterexample.
- The panel refuses unsupported setups. Use one Blender unit per metre, no parents, no active rigid bodies, no constraints, no NLA, no drivers or time remapping, no animated scene settings and no delta location. The stored check expects one action with exactly three unmodified location curves and two keys per axis.

The panel computes exact fractions from the stored float controls. It compares the degree-six Bernstein residual against the tolerance. It does not run a proof assistant. It models ideal free flight up to a catch. It does not check arbitrary geometry for collisions or model the catch, drag, deformation or spin.

## Optional Lean replay

Click **Export for Lean** on the selected flight. In a source checkout with the pinned Lean toolchain and dependencies available, run the following from the project root.

~~~sh
lake build ProofMotion proofmotion
python3 blender/replay.py blender/example.json --out build/flight
~~~

Substitute your JSON for the example. The command recomputes the answer in the compiled engine, constructs proofs from numeric input, asks Lean to check them and inspects the reported axioms. A violated or unresolved span returns a nonzero exit code even if Lean confirmed the verdict. Replay concerns the supplied controls and law. Independently check that the target, gravity, units and times describe your intended shot. See [the inverse theorems](../ProofMotion/Target.lean) and [the curve proof](../ProofMotion/CubicProof.lean).

## Build from source

Use a working directory outside cloud sync. Set `BLENDER` to the Blender executable if it is not on PATH. On macOS or Linux, `bash blender/smoke.sh` creates the ZIP under `build/`, validates the manifest, installs into an isolated local profile and exercises save, reopen, failure and restoration cases. You can also build the ZIP directly.

~~~sh
blender --command extension build --source-dir blender/proofmotion --output-filepath ProofMotion-0.2.0.zip
~~~

Tested in Blender 5.3 on macOS. The manifest targets Blender 5.0 and later. Other versions and platforms have not been tested. The extension sources in [proofmotion](proofmotion/) are GPL-3.0-or-later.
