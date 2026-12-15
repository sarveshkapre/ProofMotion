import Mathlib.Data.Real.Irrational
import ProofMotion.IsolateProof

/-! Two spheres touch at exactly one irrational time. This is input data
from examples/graze.json. Verify the returned interval in the kernel. -/
namespace Graze
open ProofMotion
set_option maxRecDepth 65000
set_option maxHeartbeats 32000000
def a : State := ⟨⟨-1,1,0⟩,0⟩
def b : State := ⟨0,0⟩
def g : Q3 := ⟨4,0,0⟩
def lo : Rat := 777472127993/1099511627776
def hi : Rat := 388736063997/549755813888
theorem answer :
    firstAccelerated a b g 0 (1/2) (1/2) 1 40 = .bracket lo hi := by decide +kernel

theorem event :
    Timed (fun t => ((a.flow g).path t).dist2 ((b.flow 0).path t))
      1 1 40 (.bracket lo hi) := by
  have v := firstAccelerated_sound a b g 0 (1/2) (1/2) 1 40 (by decide +kernel)
  rw [answer] at v
  norm_num at v
  exact v

/-- No finite rational sampling grid can see a crossing of the threshold.
The real gap is exactly the square of a quadratic. -/
theorem shape (t : ℝ) :
    ((a.flow g).path t).dist2 ((b.flow 0).path t)-1 = (2*t^2-1)^2 := by
  simp [a,b,g,State.flow,Flow.path,V3.dist2,V3.sq,V3.dot,V3.along,V3.real]
  ring

theorem only_touch (t : ℝ) (h : 0 ≤ t) :
    ((a.flow g).path t).dist2 ((b.flow 0).path t) ≤ 1 ↔ t = Real.sqrt (1/2) := by
  have hp := Real.sqrt_nonneg (1/2)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  rw [← sub_nonpos,shape]
  constructor
  · intro e
    have z : 2*t^2-1 = 0 := by nlinarith
    nlinarith
  · rintro rfl
    rw [hs]
    norm_num

theorem no_rational_detection (s : Rat) (h : 0 ≤ s) :
    1 < ((a.flow g).path s).dist2 ((b.flow 0).path s) := by
  apply lt_of_not_ge
  intro e
  have t : (s:ℝ) = Real.sqrt (1/2) := (only_touch s (Rat.cast_nonneg.mpr h)).mp e
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  have positive := Real.sqrt_nonneg (1/2)
  have he : ((2*s:Rat):ℝ) = Real.sqrt 2 := by
    rw [Rat.cast_mul,Rat.cast_ofNat,t]
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact irrational_sqrt_two ⟨_,he⟩
#print axioms event
#print axioms only_touch
#print axioms no_rational_detection
end Graze
