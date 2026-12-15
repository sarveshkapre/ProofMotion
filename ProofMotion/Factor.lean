import ProofMotion.Isolate
import ProofMotion.ArcProof

/-! A factor is only a witness. The proofs below use its checked product,
not the procedure that found it. This is important for even-multiplicity
contacts, for which the squared-distance test never changes sign. -/
namespace ProofMotion
noncomputable section
namespace Coeffs

def value : Coeffs → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x*value p x

theorem continuous (p : Coeffs) : Continuous (value p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have h : value (a::p) = fun x => (a:ℝ)+x*value p x := by ext; rw [value]
    rw [h]
    exact continuous_const.add (continuous_id.mul ih)

theorem exact_eval (p : Coeffs) (x : Rat) : (eval p x:ℝ) = value p x := by
  induction p <;> simp_all only [eval,value,Rat.cast_zero,Rat.cast_add,Rat.cast_mul]

theorem tidy_value (p : Coeffs) (x : ℝ) : value (tidy p) x = value p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [tidy]
    split
    · next h =>
      have z : value p x = 0 := by rw [← ih,h.2,value]
      simp [value,z,h.1]
    · simp only [value,ih]

theorem plus_value (p q : Coeffs) (x : ℝ) :
    value (plus p q) x = value p x + value q x := by
  induction p generalizing q with
  | nil => simp [plus,value]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,value]
    | cons b q => simp only [plus,value,Rat.cast_add,ih]; ring

theorem times_value (p : Coeffs) (a : Rat) (x : ℝ) :
    value (times p a) x = a * value p x := by
  unfold times
  induction p with
  | nil => simp [value]
  | cons b p ih => simp only [List.map_cons,value,Rat.cast_mul,ih]; ring

theorem mul_value (p q : Coeffs) (x : ℝ) : value (mul p q) x = value p x * value q x := by
  induction p with
  | nil => simp [mul,value]
  | cons a p ih => simp only [mul,plus_value,times_value,value,Rat.cast_zero,ih]; ring

/-- Every zero of a checked factor is a zero of the input over the reals. -/
theorem factor_sound (p : Coeffs) (pr : Coeffs × Coeffs) (x : ℝ)
    (h : value (checkedFactor p pr) x = 0) : value p x = 0 := by
  unfold checkedFactor at h
  split at h
  next eq => rw [← tidy_value p x,← eq,tidy_value,mul_value,h,zero_mul]
  next => exact h
end Coeffs

open V3

theorem Arc.gapPoly_value (p : Arc) (d : Rat) (t : ℝ) :
    Coeffs.value (p.gapPoly d) t = (p.eval t).sq - d := by
  let v := scale (2:Rat) (p.b-p.a)
  let w := (p.c-p.b)-(p.b-p.a)
  have h : p.eval t = p.a.real + scale t (v.real + scale t w.real) := by
    ext <;> simp [eval,v,w] <;> ring
  rw [h,sq_add,dot_scale,sq_scale,sq_add,dot_scale,sq_scale,dot_add,dot_scale]
  change Coeffs.value [p.a.sq-d,2*p.a.dot v,v.sq+2*p.a.dot w,2*v.dot w,w.sq] t = _
  simp only [Coeffs.value,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat,real_sq,real_dot]
  ring

def Probe.test (q : Probe) (t : ℝ) :=
  Coeffs.value q.factor ((q.lo:ℝ)+t*((q.hi:ℝ)-q.lo))
def Probe.Supports (q : Probe) (p : Arc) (d : Rat) :=
  ∀ t : ℝ, q.test t = 0 → (p.eval t).sq = (d:ℝ)

theorem Arc.probe_supports (p : Arc) (d : Rat) : (p.probe d).Supports p d := by
  intro t ht
  simp [probe,Probe.test] at ht
  apply sub_eq_zero.mp
  rw [← gapPoly_value]
  exact Coeffs.factor_sound _ _ _ ht

namespace Probe
variable {q : Probe} {p : Arc} {d : Rat}

theorem left_supports (h : q.Supports p d) : q.left.Supports p.left d := by
  intro t ht
  rw [Arc.subdivide_left]
  apply h
  simpa only [left,test,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,
    show (q.lo:ℝ)+t*(((q.lo:ℝ)+q.hi)/2-q.lo) = q.lo+t/2*((q.hi:ℝ)-q.lo) by ring] using ht

theorem right_supports (h : q.Supports p d) : q.right.Supports p.right d := by
  intro t ht
  rw [Arc.subdivide_right]
  apply h
  simpa only [right,test,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,
    show ((q.lo:ℝ)+q.hi)/2+t*((q.hi:ℝ)-((q.lo:ℝ)+q.hi)/2) =
      q.lo+(1+t)/2*((q.hi:ℝ)-q.lo) by ring] using ht

theorem root (h : q.Supports p d) (s : q.straddles = true) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (p.eval t).sq = (d:ℝ) := by
  have c : Continuous q.test :=
    (Coeffs.continuous _).comp (continuous_const.add (continuous_id.mul continuous_const))
  have sign : q.test 0 * q.test 1 ≤ 0 := by
    simp only [straddles,decide_eq_true_eq] at s
    have hs := (Rat.cast_le (K:=ℝ)).mpr s
    simp only [Rat.cast_mul,Rat.cast_zero,Coeffs.exact_eval] at hs
    simpa [test,add_sub_cancel] using hs
  have hit : (0:ℝ) ∈ q.test '' Set.Icc (0:ℝ) 1 := by
    rcases mul_nonpos_iff.mp sign with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Icc' zero_le_one c.continuousOn ⟨b,a⟩
    · exact intermediate_value_Icc zero_le_one c.continuousOn ⟨a,b⟩
  obtain ⟨t,⟨a,b⟩,e⟩ := hit
  exact ⟨t,a,b,h t e⟩
end Probe
end
end ProofMotion
