import BrokenCircle.Cut
import BrokenCircle.Repair
import ProofMotion.Sleeve
import ProofMotion.Reel

namespace BrokenCircle
open ProofMotion V3
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def bushing : Sleeve := ⟨61/1000,11/1000,60/1000,9/1000,22/1000⟩
theorem machined : bushing.fits = true := by decide +kernel

theorem take_safe (v : Take) : v.world.Certified := by
  cases v
  · exact control_safe
  · exact changed_safe
  · exact restored_safe

theorem clock_safe (v : Take) : v.indicators.Certified := by
  apply (System.safe_iff _).mp
  cases v <;> decide +kernel

theorem hardware (v : Take) {a : Guide} (ha : a ∈ v.world.guides) :
    a.radius = bushing.radius ∧
    (∀ t z r : ℝ, bushing.Material z r →
     (bushing.rail:ℝ) < r ∧ -(bushing.halfLength:ℝ) ≤ a.axial gravity t + z ∧
     a.axial gravity t + z ≤ a.length + bushing.halfLength) ∧
    ∀ t : ℝ, 0 ≤ t →
    ((∃ z r : ℝ, bushing.Material z r ∧ r ≤ bushing.collar ∧
      a.axial gravity t + z = a.length+bushing.halfLength) ↔ a.arrival gravity ≤ t) := by
  have hg : v.world.field = gravity := by cases v <;> rfl
  have hv := (take_safe v).1.2 a ha
  rw [hg] at hv
  have hr : ∀ x ∈ v.world.guides, x.radius = bushing.radius := by cases v <;> decide +kernel
  exact ⟨hr _ ha,fun _ _ _ hm => Guide.assembly hv machined hm _,
    fun _ ht => Guide.collar_contact hv machined ht⟩

def zfield : Q3 := ⟨0,0,-(981/200)⟩

/-- A vertical indicator in half the field displays exactly the radius of
the corresponding circle, clamped to zero once that circle collapses. -/
theorem reading {a : Guide} {e : Rat} (he : a.event zfield = e)
    (hh : a.start.z = 981*e/400) (hz : a.stop.z = 0)
    (hv : (a.rate zfield).z = -(981/400)) (t : ℝ) :
    (a.position zfield t).z = max 0 (ringRadius (981/100) e (t^2)) := by
  rw [Guide.position,Guide.center,he,ringRadius]
  simp only [Rat.cast_div,Rat.cast_ofNat]
  split
  next h =>
    rw [max_eq_left (by linarith)]
    simp [hz]
  next h =>
    rw [max_eq_right (by linarith)]
    simp [along,hh,hv]
    ring

theorem readouts (v : Take) (t : ℝ) :
    let second := if v = .changed then late else early
    ((gauge 0 1).position zfield t).z = max 0 (ringRadius (981/100) early (t^2)) ∧
    ((gauge 1 (if v = .changed then 353/320 else 1)).position zfield t).z =
      max 0 (ringRadius (981/100) second (t^2)) := by
  dsimp only
  constructor
  · apply reading <;> decide +kernel
  · cases v <;> apply reading <;> decide +kernel

theorem runtime : frameCount = fps * 96 := by decide +kernel

theorem precise_edits :
    (slow 150).stamp 149 < early ∧ (slow 150).stamp 150 = early ∧
    (slow 900).stamp 899 < early ∧ (slow 900).stamp 900 = freeze.stamp 0 ∧
    freeze.stamp 119 = (slow 900 1).stamp 0 ∧ (slow 900 1).stamp 0 = early ∧
    (slow 900 1).stamp 45 < late ∧ late < (slow 900 1).stamp 46 ∧
    realtime.stamp 19 < early ∧ early < realtime.stamp 20 ∧
    realtime.stamp 20 < late ∧ late < realtime.stamp 21 ∧
    (slow 180).stamp 179 < early ∧ (slow 180).stamp 180 = early := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The delivery contains exactly five centers, two readings and five
release markers per frame. A stationary strip checks the apparatus. Units are metres. -/
abbrev Packet := List Nat × List Nat × List Nat

def Covers : List Clip → List Packet → Prop
  | [],[] => True
  | s::ss,(body,dial,markers)::ps =>
    Tape.Strip 10000000 s.take.world s.clock s.count body ∧
    Tape.Strip 10000000 s.take.indicators s.clock s.count dial ∧
    Tape.Strip 10000000 s.take.world hold s.count markers ∧ Covers ss ps
  | _,_ => False

theorem no_dropped_frames {ss : List Clip} {ps : List Packet} (h : Covers ss ps) :
    (ps.map fun r => r.1.length).sum = (ss.map Clip.count).sum ∧
    (ps.map fun r => r.2.1.length).sum = (ss.map Clip.count).sum ∧
    (ps.map fun r => r.2.2.length).sum = (ss.map Clip.count).sum := by
  induction ss generalizing ps with
  | nil => cases ps <;> simp_all [Covers]
  | cons s ss ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      obtain ⟨a,b,c,h⟩ := h
      obtain ⟨u,v,y⟩ := ih h
      simp only [List.map_cons,List.sum_cons,a.length,b.length,c.length,u,v,y,and_self]
end BrokenCircle
