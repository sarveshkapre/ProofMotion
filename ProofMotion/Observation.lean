import ProofMotion.Reel
import ProofMotion.Isochrony

/-! Error propagation from finite observations. This module uses the
actual binary32 observations, including their order in a strip, to
bound world-space distances. These statements do not assume a rasterizer. -/
namespace ProofMotion
open V3
noncomputable section

namespace Tape

def slot (p : Nat) : Nat → Nat
  | 0 => p
  | i+1 => slot (rest p) i

/-- Use only after checking the point. The sentinel and finite words
are checked by Point and Row. Unknown words have a dummy total value. -/
def reading (p : Nat) : ℝ :=
  (((ProofMesh.PLY.scaledBinary32 (word p)).getD 0 : Int):ℝ)/(den:ℝ)

def observed (p i : Nat) : R3 :=
  let r := slot p i
  ⟨reading r,reading (next r),reading (next (next r))⟩

def Within (e : ℝ) (v x : R3) : Prop :=
  |v.x-x.x| ≤ e ∧ |v.y-x.y| ≤ e ∧ |v.z-x.z| ≤ e

theorem reading_error {N p : Nat} {x : ℝ} (a : Accurate N p x) :
    |reading p - x| ≤ 1/(N:ℝ) := by
  obtain ⟨z,h,e⟩ := a
  simpa only [reading,h,Option.getD_some] using e

theorem point_error {N p i : Nat} {x : R3} (a : Point N (slot p i) x) :
    Within (1/(N:ℝ)) (observed p i) x :=
  ⟨reading_error a.1, reading_error a.2.1, reading_error a.2.2⟩

theorem slot_at {N p i : Nat} {xs : List R3} {x : R3}
    (a : Row N p xs) (h : xs[i]? = some x) : Point N (slot p i) x := by
  induction i generalizing p xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      have hb : b = x := by simpa using h
      subst b
      exact a.1
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons b xs => exact ih a.2 (by simpa using h)

theorem strip_observation {N n : Nat} {w : System} {c : Clock} {ps : List Nat}
    (s : Strip N w c n ps) (i : Fin n) {k : Nat} {a : Guide} (ha : w.guides[k]? = some a) :
    Within (1/(N:ℝ)) (observed (ps.get ⟨i.val,s.length.symm ▸ i.isLt⟩) k)
      (a.position w.field (c.time i.val)) := by
  apply point_error
  apply slot_at (s.frame i)
  simp [System.positions,ha]

/-- Weighted interpolation between two endpoints is confined to the
same coordinate band, even if the endpoints are from different clips. -/
theorem affine_band {e y a b u : ℝ} (ha : |a-y| ≤ e) (hb : |b-y| ≤ e)
    (hu : 0 ≤ u) (hv : u ≤ 1) : |(1-u)*a+u*b-y| ≤ e := by
  rw [show (1-u)*a+u*b-y = (1-u)*(a-y)+u*(b-y) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv),abs_of_nonneg hu]
  have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv))
                       (mul_le_mul_of_nonneg_left hb hu)
  exact h.trans_eq (by ring)

end Tape

/-- A general L1 perturbation estimate for a two-dimensional range. -/
def range2 (x z : ℝ) := Real.sqrt (x^2+z^2)

private theorem shift_x (x y z : ℝ) : range2 x z ≤ |x-y| + range2 y z := by
  have nn : 0 ≤ range2 y z := Real.sqrt_nonneg _
  have h : range2 y z ^ 2 = y^2+z^2 := Real.sq_sqrt (by positivity)
  have f : range2 x z ^ 2 = x^2+z^2 := Real.sq_sqrt (by positivity)
  have hy : |y| ≤ range2 y z := by nlinarith [sq_abs y,sq_nonneg z]
  have k : (x-y)*y ≤ |x-y| * range2 y z := (le_abs_self ((x-y)*y)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  nlinarith [sq_abs (x-y),abs_nonneg (x-y)]

theorem range2_error (x y z w : ℝ) : |range2 x z-range2 y w| ≤ |x-y|+|z-w| := by
  have swap (a b : ℝ) : range2 a b = range2 b a := by unfold range2; rw [add_comm]
  have aux (a b c d : ℝ) : range2 a c - range2 b d ≤ |a-b|+|c-d| := by
    have k := shift_x c d b
    rw [swap c b,swap d b] at k
    linarith [shift_x a b c]
  rw [abs_le]
  have k := aux y x w z
  rw [abs_sub_comm y x,abs_sub_comm w z] at k
  exact ⟨by linarith,aux x y z w⟩

/-- With absolute error ε in both coordinates and the radius, an observed
point is within 4ε of its tangent-circle equation, including collapse. -/
theorem ring_observed {x z r X Z R e : ℝ} (hr : 0 ≤ r) (hq : x^2 + (z-r)^2 = r^2)
    (hx : |X-x| ≤ e) (hz : |Z-z| ≤ e) (hd : |R-r| ≤ e) :
    |range2 X (Z-R) - R| ≤ 4*e := by
  have eq : range2 x (z-r) = r := by rw [range2,hq,Real.sqrt_sq hr]
  have b := range2_error X x (Z-R) (z-r)
  rw [eq,show Z-R-(z-r) = (Z-z)-(R-r) by ring] at b
  have h := abs_sub_le (range2 X (Z-R)) r R
  rw [abs_sub_comm r R] at h
  linarith [abs_sub (Z-z) (R-r)]

/-- The stationary center after the catch lies on the zero-radius circle. -/
theorem Guide.clamped_circle {a : Guide} {g : Rat} (h : a.valid (down g) = true)
    (hg : 0 ≤ g) (hy : a.start.y = a.stop.y) (t : ℝ) :
    InRing (a.position (down g) t - a.stop.real)
      (max 0 (ringRadius g (a.event (down g)) (t^2))) := by
  have hp : 0 ≤ (g:ℝ) := Rat.cast_nonneg.mpr hg
  rcases le_total (t^2) (a.event (down g):ℝ) with hs|hs
  · rw [max_eq_right (by unfold ringRadius; exact div_nonneg (mul_nonneg hp (sub_nonneg.mpr hs)) (by norm_num))]
    exact Guide.on_circle h hy hs
  · have hr : ringRadius g (a.event (down g)) (t^2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp (sub_nonpos.mpr hs)) (by norm_num)
    rw [max_eq_left hr,Guide.position,Guide.center_right hs]
    simp [InRing]

end
end ProofMotion
