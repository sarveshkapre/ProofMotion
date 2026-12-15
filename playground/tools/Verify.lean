import ProofMotion.Dynamics
import ProofMotion.GridProof
import ProofMotion.DesignProof
import ProofMotion.Isochrony
import BrokenCircle.Proof
import Mathlib.Data.Real.Irrational

/-! Real-time model of the draggable target. Frame numbers count from zero.
An exact camera hit can be designed by moving the target horizontally. -/
namespace Exhibit
open ProofMotion V3
noncomputable section
def moving : State := ⟨⟨-1,1,0⟩,0⟩
def target (x : Rat) : State := ⟨⟨x,0,0⟩,0⟩
def field : Q3 := ⟨4,0,0⟩
def sep (x : Rat) (t : ℝ) :=
  ((moving.flow field).path t).dist2 (((target x).flow 0).path t)
def event (x : Rat) := (1+x)/2

theorem shape (x : Rat) (t : ℝ) :
    sep x t - 1 = (2*t^2-1-(x:ℝ))^2 := by
  simp [sep,moving,target,field,State.flow,Flow.path,V3.dist2,V3.sq,V3.dot,V3.along,V3.real]
  ring

theorem no_overlap (x : Rat) (t : ℝ) : 1 ≤ sep x t :=
  by rw [← sub_nonneg, shape]; exact _root_.sq_nonneg _

theorem touching (x : Rat) (t : ℝ) :
    sep x t ≤ 1 ↔ t^2 = (event x:ℝ) := by
  rw [← sub_nonpos,shape,event,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat]
  constructor
  · intro h
    have e : 2*t^2-1-(x:ℝ) = 0 := by nlinarith
    linarith
  · intro h
    have e : 2*t^2-1-(x:ℝ) = 0 := by linarith
    rw [e]; norm_num

theorem unique_touch {x : Rat} (hx : -1 ≤ x) (t : ℝ) (ht : 0 ≤ t) :
    sep x t ≤ 1 ↔ t = Real.sqrt (event x) := by
  have he : (0:ℝ) ≤ event x := Rat.cast_nonneg.mpr (by unfold event; linarith)
  have hs := Real.sq_sqrt he
  have hn := Real.sqrt_nonneg (event x:ℝ)
  rw [touching]
  constructor
  · intro h; nlinarith
  · intro h; rw [h,hs]

theorem original_missed (s : Rat) (hs : 0 ≤ s) : 1 < sep 0 s := by
  apply lt_of_not_ge
  intro bad
  have h := (touching 0 s).mp bad
  have he : ((2*s:Rat):ℝ) = Real.sqrt 2 := by
    simp [event] at h
    rw [Rat.cast_mul,Rat.cast_ofNat]
    have hk := Rat.cast_nonneg (K:=ℝ) |>.mpr hs
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact irrational_sqrt_two ⟨_,he⟩

theorem camera_iff (x : Rat) (j f : Nat) :
    sep x ((j:ℝ)/f) ≤ 1 ↔ ((j:Rat)/f)^2 = event x := by
  rw [touching]
  have he : ((((j:Rat)/f)^2:Rat):ℝ) = ((j:ℝ)/f)^2 := by simp
  rw [← he,Rat.cast_inj]

def aim (j f : Nat) : Rat := 2*((j:Rat)/f)*((j:Rat)/f)-1

theorem captured (j f : Nat) : sep (aim j f) ((j:ℝ)/f) ≤ 1 := by
  rw [camera_iff,aim,event]; ring

theorem brackets {x : Rat} (hx : -1 ≤ x) (f : Nat) :
    (Grid.before (event x) f : ℝ) ≤ Real.sqrt (event x)*f ∧
    Real.sqrt (event x)*f < (Grid.before (event x) f:ℝ)+1 :=
  Grid.floor_exact (by unfold event; linarith) f

/-- Algebra used in the zoom lens. Stable even when the surfaces almost touch. -/
theorem gap_formula (x : Rat) (t : ℝ) :
    Real.sqrt (sep x t) - 1 =
      (2*t^2-1-(x:ℝ))^2 / (Real.sqrt (sep x t) + 1) := by
  have h : 0 ≤ sep x t := by linarith [no_overlap x t]
  rw [← shape, eq_div_iff (by positivity : Real.sqrt (sep x t) + 1 ≠ 0)]
  nlinarith [Real.sq_sqrt h]

/-- The equality of integer bounds used by the UI decides capture exactly. -/
theorem camera_decision {x : Rat} (hx : -1 ≤ x) {f : Nat} (hf : 0 < f) :
    Grid.before (event x) f = Grid.atOrAfter (event x) f ↔
      ∃ j : Nat, sep x ((j:ℝ)/f) ≤ 1 := by
  have he : 0 ≤ event x := by unfold event; linarith
  have hp : (0:ℝ) < f := by exact_mod_cast hf
  obtain ⟨lo,hi⟩ := brackets hx f
  constructor
  · intro h
    refine ⟨Grid.before (event x) f, ?_⟩
    rw [unique_touch hx _ (by positivity), div_eq_iff hp.ne']
    exact le_antisymm lo ((Grid.first_grid_point he f _).mp h.ge)
  · rintro ⟨j,hj⟩
    rw [unique_touch hx _ (by positivity), div_eq_iff hp.ne'] at hj
    rw [← hj] at lo hi
    have e : Grid.before (event x) f = j := by
      have a : Grid.before (event x) f ≤ j := by exact_mod_cast lo
      have b : j < Grid.before (event x) f + 1 := by exact_mod_cast hi
      omega
    rw [e]
    apply le_antisymm
    · exact_mod_cast (hj.le.trans ((Grid.first_grid_point he f _).mp (le_refl _)))
    · exact (Grid.first_grid_point he f _).mpr hj.ge

/-- The blue control is a displacement in metres from the synchronized start. -/
def blueLane (d : Rat) := BrokenCircle.lane (-4/5+d) (-14/25) (2/5)

theorem time_difference (d g : Rat) (hg : 0 < g) :
    (blueLane d).event (down g) - BrokenCircle.original.event (down g) =
      d*(5*d-8)/g := by
  simp [blueLane,BrokenCircle.original,BrokenCircle.lane,Guide.event,
    Guide.drive,Guide.delta,down,V3.sq,V3.dot]
  field_simp
  ring

theorem controls {d g : Rat} (hd : d ≤ 1/10) (hg : 0 < g) :
    ((blueLane d).event (down g) = BrokenCircle.original.event (down g) ↔ d = 0) ∧
    ((blueLane d).event (down g) < BrokenCircle.original.event (down g) ↔ 0 < d) := by
  have h : 5*d-8 < 0 := by linarith
  rw [← sub_eq_zero, ← sub_neg, time_difference d g hg]
  constructor
  · rw [div_eq_zero_iff, mul_eq_zero]
    simp [ne_of_lt h,hg.ne']
  · rw [div_neg_iff, mul_neg_iff]
    constructor
    · rintro (⟨a,b⟩|⟨(⟨a,b⟩|⟨a,b⟩),c⟩) <;> linarith
    · exact fun a => Or.inr ⟨Or.inl ⟨a,h⟩,hg⟩

#print axioms gap_formula
#print axioms camera_decision
#print axioms time_difference
#print axioms controls
#print axioms ProofMotion.Grid.nearest_minimizes
#print axioms ProofMotion.Guide.on_circle
#print axioms ProofMotion.Guide.retimed_unique
#print axioms no_overlap
#print axioms touching
#print axioms unique_touch
#print axioms original_missed
#print axioms camera_iff
#print axioms captured
#print axioms brackets
#print axioms ProofMotion.Guide.retimed_event
#print axioms ProofMotion.System.synchronized
#print axioms BrokenCircle.delay_milliseconds
#print axioms BrokenCircle.two_circles
end
end Exhibit
