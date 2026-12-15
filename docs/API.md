# Working with ProofMotion

Use [pm.py](../pm.py) from the project root after `lake build`. The numeric implementation is Lean. Python validates named data, calls the executable and can reconstruct small Lean proofs. For a local library use `import ProofMotion`. [The API examples](../tools/check_receipts.py) include a call to every operation.

## A new experiment in a few lines

Two balls approach in a common field. Start with [elastic.json](../examples/elastic.json) and change just one parameter.

~~~python
import pm
from fractions import Fraction

shot = pm.load("examples/elastic.json")
shot["restitution"] = "1/2"
receipt = pm.receipt(shot)
assert Fraction(receipt["answer"]["loss"]) == Fraction(27, 4)
print(pm.replay(receipt, shot, kernel=True))
~~~

The two unit masses each approach at 3 m/s horizontally. They separate at 1.5 m/s along the same line. Gravity contributes equal vertical velocity to both. The impact dissipates 6.75 joules.

## Requests and evidence

Every request is one JSON object with `op` and precisely the fields in the tables below. Use ordinary integers, quoted decimal strings such as `"-9.81"` or quoted fractions such as `"1/60"`. Use a positive denominator. Fractions are reduced for computation. Bare JSON floats, exponents, booleans used as numbers, extra fields and duplicate keys are rejected by the JSON client. For standard input use `-`. The Python API takes a dictionary.

~~~sh
mkdir -p build
python3 pm.py run examples/crossing.json
python3 pm.py seal examples/crossing.json >build/crossing.json
python3 pm.py replay build/crossing.json --against examples/crossing.json --kernel
python3 pm.py theorem build/crossing.json --against examples/crossing.json >build/Claim.lean
lake env lean -s 65536 build/Claim.lean
~~~

- `run` computes. `seal` packages the exact input and output with a SHA-256 digest of canonical JSON. The digest detects changes relative to a known value. It conveys no identity or signature.
- `replay` checks the expected input, digest and a fresh computation. Object key order and whitespace are immaterial. The intended input distinguishes `"1/2"` from `"0.5"`, even though they have equal numerical values.
- `--kernel` also reconstructs a typed Lean statement and checks it. `theorem` exports the source after recomputing. Inspect the statement for the specific property you need. No strings from the request are treated as Lean code. The CLI requires `--against`. Python callers should pass an independently known reference as the second argument to `pm.replay`.
- A successful replay of the crossing has `matched: true` and `safe: false`. The underlying proof even establishes the failure of the continuous clearance condition. Inspect the verdict before rendering. An error, a timeout or `unresolved` gives no permission to assume clearance.

## Quantities and clocks

A vector is a three-element XYZ array. Use one consistent unit system. The examples use metres, seconds and kilograms. A body state has `position` and `velocity` vectors. A field is a constant acceleration vector. Radii and tolerances are nonnegative. Distances ending in `2` are squared.

**The guide clock uses s = t².** Fields `event_s`, `events_s`, `finish_s`, `closest_s`, `first_s`, `unit_s` and `times_s` refer to squared elapsed seconds. A symbolic root is `offset − √radicand`. Take one further square root to convert a guide’s `first_s` into seconds. `time` and `duration` in free flight, bounce and animation channels are ordinary seconds. The `first` field for two free balls is already in seconds. Ray time is a ray parameter.

## Constrained motion and timing

A `scene` contains `field` and `guides`. Each guide has `start`, `stop` and `radius`. A slider is released at rest, moves without friction and is held at its stop. For displacement Δ from start to stop, require Δ ≠ 0 and g · Δ > 0. Let E = 2‖Δ‖²/(g · Δ). The center is start + min(s/E, 1) Δ. The checked collision shape is a closed ball, so even tangency counts as a contact.

| Operation | Additional fields | Result |
|---|---|---|
| `guides` | `scene` | Per-guide event times squared and accelerations, latest event, tie, minimum squared center distances, closest times, first contacts and strict clearance on the entire motion. Pair indices start at zero. |
| `retime` | `scene finish_s` | Solve for every start on its original line with a new positive E, preserving field, stop, radius and constrained acceleration. Inspect the new `report.safe` because moving starts can create contacts. |
| `pose` | `scene pose` | Apply two plane reflections with nonzero normals `normal_a` and `normal_b` and then translate by `offset`. Rotate the field with the geometry. Return the transformed scene and report. |
| `at` | `scene times_s` | Positions at supplied nonnegative squared times, in input order, then guide order. |
| `frames` | `scene unit_s offset step count` | Times squared and positions for i = 0…count−1. Time is √unit_s × (offset + step × i). Use positive `unit_s` and nonnegative offset and step. Zero step gives a hold. |
| `grid` | `event_s rate` | For a zero-based regular grid, `before` is floor, `at_or_after` is ceiling and `nearest` rounds ties up. All three are equal on a grid point. |

`at` and `frames` evaluate even a scene whose paths cross. Check `guides` separately before accepting it. [The track exporter](BLENDER.md) requires clearance. The guide model includes the time between the two stops. It has no automatic collision response between sliders.

~~~python
import pm
w = pm.load("examples/changed.json")["scene"]
assert not pm.run({"op": "guides", "scene": w})["tied"]
repaired = pm.run({"op": "retime", "scene": w, "finish_s": "400/981"})
assert repaired["report"]["safe"] and repaired["report"]["tied"]
assert repaired["scene"] == pm.load("examples/restored.json")["scene"]
~~~

## Free motion, impact and contact

For `balls` and `isolate` use two states `a` and `b`, accelerations `field_a` and `field_b`, radii `radius_a` and `radius_b` and a positive `duration`. The contact predicate is distance ≤ sum of radii. Initial overlap is a contact at zero.

| Operation | Additional fields | Result |
|---|---|---|
| `step` | `body field time` | Constant-acceleration position, velocity and specific energy at a signed time. |
| `balls` | Both states, fields, radii, duration and `depth` | Equal fields give an exact test and symbolic `first` or null. Otherwise the bounded subdivision checks the relative quadratic curve. A contact `witness_time` lies inside the tested interval and need not be the first contact. |
| `isolate` | Both states, fields, radii, duration and `bits` | `clear`, `unresolved`, or a closed `bracket` containing the first contact in seconds. Width ≤ duration / 2^bits. |
| `arc` | `points radius depth` | Three ordered quadratic Bézier control points against a closed ball about the origin. `contact` includes a rational parameter `fraction` in [0,1]. Also `clear` or `unresolved`. |
| `arc_first` | `points radius bits` | As for `isolate` on the unit parameter interval of a quadratic Bézier curve. |
| `impact` | `velocity_a velocity_b mass_a mass_b normal restitution` | For a smooth approaching pair, return outgoing velocities, impulse on A, normal, kinetic energies and loss. Assumes contact has been established separately. |
| `bounce` | `a b field radius_a radius_b mass_a mass_b restitution time` | Check a proposed nonnegative rational instant of approaching contact in a shared field, then return the response. The associated theorem gives absence of earlier contact and subsequent penetration for the isolated pair. |

Use positive masses, a restitution coefficient between 0 and 1 inclusive and a nonzero normal directed from B toward A. Scaling the normal by a positive number leaves the response unchanged. A grazing touch with zero normal speed is outside the approaching-impact rule. Repeated collisions, spins and simultaneous multi-body resolution require additional laws.

For narrow grazing contacts try `isolate`. See [the irrational touch](../examples/Graze.lean). An inconclusive subdivision must never be interpreted as a miss. Increasing the budget can help and is no guarantee of a decisive answer.

## Geometry and animation

| Operation | Additional fields | Result |
|---|---|---|
| `orient` | `a b c d` | Signed sixfold tetrahedral volume. Zero means coplanar points, including degenerate configurations. |
| `segment` | `start end point` | Nearest point on the closed segment and squared distance. A zero-length segment is allowed. |
| `ray` | `a b c origin direction` | Triangle vertices and ray with nonzero direction. Transverse rays return `hit` or `miss` with plane intersection, ray parameter and barycentric parameters u,v. `parallel` includes coplanar rays. `degenerate` means zero face normal. Neither is a certified miss. |
| `curve` | `position velocity acceleration duration tolerance controls` | A scalar channel against x₀ + v₀t + at²/2. Supply null to construct an ideal span or four ordered [time, value] controls from 0 to duration. Returns an ideal replacement, a uniform error bound, and `certified`, `violated` with a witness, or `unresolved`. |

For mesh topology, discrete dimensions and translation sweeps use [Surface](../ProofMotion/Mesh.lean) and [MeshDemo](../examples/MeshDemo.lean) directly from Lean. The sweep uses a coordinatewise tolerance for triangle surfaces. Surface clearance alone cannot rule out solid containment.

## Operational limits

These are implementation budgets, separate from mathematical hypotheses. A valid request can still exceed local time, memory or proof budgets. Split long recordings into shorter clips with known time origins.

- The JSON client reads up to 4 MiB. An input rational is at most 256 characters. Natural counts are unquoted nonnegative integers. The client caps rates at 250,000. `depth` ≤ 16 and `bits` ≤ 96.
- Native requests support at most 128 guides, 50,000 generated frames and 250,000 guide positions per `frames` or `at` request.
- A JSON receipt must fit 4 MiB. Guide receipt proofs allow 12 guides. Position receipt proofs allow 12 guides, 250 rows and 600 positions.
- For larger recordings use [track.py](../tools/track.py). Its proof export allows 12 guides, 5,000 frames and 25,000 positions. Binary32 comparison there is per coordinate with an explicit tolerance.

The direct Lean API has its own type-level hypotheses. Consult [the verification map](VERIFICATION.md) before relying on a guarantee.

## Import the engine in a separate Lean project

This example was built as a separate package beside ProofMotion with the same toolchain and pinned dependencies. It uses gravity in the negative Y direction. The second slider starts farther away. The solver moves its start to (5/2, 1/2, 1) and leaves the first unchanged. The proof covers all real times.

Put the following in `Exhibit/lakefile.lean`.

~~~lean
import Lake
open Lake DSL
package Exhibit
require ProofMotion from "../ProofMotion"
@[default_target] lean_lib Exhibit
~~~

Copy ProofMotion’s `lean-toolchain` into the sibling directory and save the following as `Exhibit/Exhibit.lean`.

~~~lean
import ProofMotion

open ProofMotion
namespace Exhibit

def setup : ProofMotion.System :=
  ⟨⟨0,-10,0⟩, [⟨⟨0,1,0⟩, ⟨0,0,0⟩, 1/16⟩, ⟨⟨3,1,1⟩, ⟨2,0,1⟩, 1/12⟩]⟩

def display := setup.synchronize (1 / 5)

theorem start_exact : display.guides.map Guide.start = [⟨0,1,0⟩, ⟨5/2,1/2,1⟩] := by
  decide +kernel

theorem clear : display.Certified :=
  (ProofMotion.System.safe_iff display).mp (by decide +kernel)

theorem tie : ∀ a ∈ display.guides, a.arrival setup.field = Real.sqrt (1/5 : Rat) :=
  (ProofMotion.System.synchronized
    ((ProofMotion.System.valid_iff setup).mp (by decide +kernel))
    (e := 1 / 5) (by decide +kernel)).2

#print axioms clear
#print axioms tie
end Exhibit
~~~

Run `lake build` from the sibling directory with the reviewed dependencies available. The new module imports only ProofMotion. No film module, Python entry point or renderer is involved.
