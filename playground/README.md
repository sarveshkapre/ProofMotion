# ProofMotion Playground

Save [public/index.html](public/index.html) to your computer and open it in a modern browser. On GitHub use the download button on the file page. JavaScript and Canvas 2D are required. The experiments, artwork, reference data and audio synthesizer are embedded. No installation, login, service, external assets, Lean or AI model is needed to play.

## Try these two experiments

**The Broken Circle**

Press Play. In the original setup the blue bead loses by about 32.12 milliseconds. Select the silver finish time to freeze the picture when four beads have arrived. In 3D you can see the separate lanes.

Drag the blue bead right until it wins. Try Earth, the Moon and Mars. Choosing **On circle** returns it to the original synchronized coordinates. **Make it a tie** solves a different puzzle by moving it along its current rail until it reaches the circle. The resulting start can have a different height. The other four starts stay where they were.

**The Collision Between Frames**

Leave the gold ball centered. Select **Touch**, then **Frame 3**. The balls touch once at about 707.107 ms. The photo at 750 ms shows a 7.782 mm gap. Switch to 1,000 fps and the nearest photo still misses, by about 45.6 nanometres of separation. The magnified cross-section shows why.

At 4 fps, drag the gold ball slightly right or use **Catch on frame 3**. With the target 12.5 cm right of center, the contact lands at exactly 750 ms. Changing the frame rate leaves the physical target in place. Step to a different reachable frame to design a new hit. With the target centered, no whole-number frame rate starting at zero captures the exact instant.

### Controls

- Select **Why?** for an explanation and an optional derivation. In the frame diagram the exposure times and touch point are clickable.
- Use the timeline to scrub. In Frames mode it snaps to photos. Time zero counts as frame zero. The two step buttons move to the previous and next camera times.
- In slow continuous playback, time visibly freezes for 1.25 seconds at contact. Select 1× for an uninterrupted physical clock. Frames mode draws samples at the requested rate, limited by the display refresh during playback. Stepping lets you inspect each one.
- Space plays or pauses when focus is on the page. R resets time and V toggles the view. Arrows step time or adjust the focused slider. On a position control, Shift and an arrow move ten increments. Escape closes a dialog, the picker or the expanded view. Focused buttons and select boxes retain their usual keys.
- Sound starts muted. Enable the speaker for synthesized event tones. Audio is illustrative and depends on the browser and device.
- Each experiment remembers its settings while the page stays open. The question mark offers **Restore this experiment**. Reload to clear both.

## What is verified

The race implements the straight, frictionless, constant-gravity slides in ProofMotion 0.1.0 and BrokenCircle.Setup. The beads start at rest and stay put at their stops. Their centers lie in planes separated by 28 cm. The display overlays those planes in front view. The two glowing rings trace projected bead centers.

For vertical drop h and horizontal displacement x, the squared arrival time is 2(x² + h²)/(g h). A bead has travelled the fraction min(1, t² / arrival²) of the rail at time t. Moving the blue release point horizontally by d metres changes the squared time by d(5d − 8)/g. This controls which bead arrives first. The repair uses the engine’s retiming operation and keeps the direction and acceleration of the selected rail.

The second experiment extends examples/graze.json from the engine. Each sphere has radius 0.5 m. The upper sphere accelerates horizontally at 4 m/s² from rest at x = −1 m. The lower sphere is fixed at x = b. The vertical center distance is 1 m. They touch when 2t² − 1 = b. This ideal tangency has no inward normal speed. Exposure duration is zero. Ordinary cameras integrate over time.

The exact squared separation is 1 + (2t² − 1 − b)². The lens computes surface separation as u² / (sqrt(1 + u²) + 1), where u is the horizontal offset of the centers. This avoids subtracting nearly equal numbers. The magnification adapts to the separation. Lighting, contact highlights, trails, reference marks and time holds are presentation choices.

- **tools/Verify.lean** proves the event characterization, non-overlap, uniqueness for nonnegative time, the miss at every nonnegative rational time in the original scene, placement for an exact photo, the floor/ceiling capture decision, the separation formula, and the effect of the race control. It also audits relevant existing ProofMotion and BrokenCircle declarations.
- **tools/Catalog.lean** generates **evidence/catalog.json** from the engine. The data covers 201 horizontal offsets in millimetres, three gravity values, corrected starts, safety checks for each pair of configurations, and 101 target positions in centimetres at ten frame rates. The original grazing time has a 40-bit isolating interval.
- **evidence/Verify.log** records the printed dependencies of 18 declarations. The replay lists only the standard axioms propext, Classical.choice and Quot.sound. Rechecking requires the matching built engine.
- The browser uses those tables, integer comparisons for camera-aligned rational targets, and floating-point evaluation for time and drawing. The Lean results apply to the stated mathematical models. Reference serialization, JS behavior, the approximate display, sound, the playback clock and individual pixels are tested or illustrative, outside the formal proof.

## Source and verification

Run these commands from the `playground` directory. Only standard Python and Node.js libraries are used. No package installation is required. The following commands were exercised with Python 3.14 and Node.js 25.

```sh
python3 -IB tools/build.py
python3 -IB tools/check.py
```

The standard check rebuilds the HTML in a temporary folder and compares its bytes. It checks resource references, parses the script, compares embedded evidence, runs a separate rational oracle and exercises the model and its timing controls. The saved transcript check is a consistency test. It does not invoke Lean.

For a full replay, use the pinned Lean 4.15.0 toolchain. Build the engine in the parent directory, then run the two checks from here.

~~~sh
(cd .. && lake build ProofMotion BrokenCircle proofmotion)
export PM_ROOT="$(cd .. && pwd)"
sh tools/recheck.sh
python3 -IB tools/check.py
~~~

The Lean check rechecks the Lean file and regenerates the catalog, comparing both outputs byte for byte. With PM_ROOT set, the second also submits 36 exported setups to the compiled engine. **How the physics is checked → Check this setup yourself** downloads the current physical inputs. To replay them directly, use the matching file name.

```sh
python3 -IB "$PM_ROOT/pm.py" run circle.json
python3 -IB "$PM_ROOT/pm.py" run collision.json
```

The JSON contains the physical experiment. The camera, viewport, audio and display speed stay in the playground.

## Extending the playground

The pure model, sampling functions, camera and export operations live in **src/physics.mjs**. The lighting and procedural materials are in **src/optics.mjs**. **src/stage.mjs** maps positions to the canvas and draws the lens. **src/ui.mjs** manages controls, playback, explanations and keyboard input. Edit **src/page.html** and **src/style.css** for layout.

The bundle inlines the modules in dependency order. Run the builder after editing them.
