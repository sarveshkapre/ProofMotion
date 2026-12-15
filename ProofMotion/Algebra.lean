import ProofMotion.Kernel
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Small Cartesian algebra used both by the exact kernel and its real model. -/
namespace ProofMotion

abbrev R3 := V3 ℝ

namespace V3
variable {α : Type}

@[ext] theorem ext {p q : V3 α} (hx : p.x = q.x) (hy : p.y = q.y)
    (hz : p.z = q.z) : p = q := by
  cases p; cases q; simp_all

variable [CommRing α]
@[simp] theorem add_x (a b : V3 α) : (a+b).x = a.x+b.x := rfl
@[simp] theorem add_y (a b : V3 α) : (a+b).y = a.y+b.y := rfl
@[simp] theorem add_z (a b : V3 α) : (a+b).z = a.z+b.z := rfl
@[simp] theorem sub_x (a b : V3 α) : (a-b).x = a.x-b.x := rfl
@[simp] theorem sub_y (a b : V3 α) : (a-b).y = a.y-b.y := rfl
@[simp] theorem sub_z (a b : V3 α) : (a-b).z = a.z-b.z := rfl
@[simp] theorem neg_x (a : V3 α) : (-a).x = -a.x := rfl
@[simp] theorem neg_y (a : V3 α) : (-a).y = -a.y := rfl
@[simp] theorem neg_z (a : V3 α) : (-a).z = -a.z := rfl
@[simp] theorem zero_x : (0 : V3 α).x = 0 := rfl
@[simp] theorem zero_y : (0 : V3 α).y = 0 := rfl
@[simp] theorem zero_z : (0 : V3 α).z = 0 := rfl
@[simp] theorem scale_x (a : V3 α) (s : α) : (scale s a).x = s*a.x := rfl
@[simp] theorem scale_y (a : V3 α) (s : α) : (scale s a).y = s*a.y := rfl
@[simp] theorem scale_z (a : V3 α) (s : α) : (scale s a).z = s*a.z := rfl

theorem dot_symm (a b : V3 α) : a.dot b = b.dot a := by simp [dot,mul_comm]
theorem dot_add (a b c : V3 α) : a.dot (b+c) = a.dot b + a.dot c := by
  simp only [dot,add_x,add_y,add_z]; ring
theorem dot_sub (a b c : V3 α) : a.dot (b-c) = a.dot b - a.dot c := by
  simp only [dot,sub_x,sub_y,sub_z]; ring
theorem dot_scale (a b : V3 α) (u : α) : a.dot (scale u b) = u*a.dot b := by
  simp [dot]; ring
theorem scale_dot (a b : V3 α) (u : α) : (scale u a).dot b = u*a.dot b := by
  simp [dot]; ring
theorem scale_scale (a : V3 α) (s t : α) : scale s (scale t a) = scale (s*t) a := by
  ext <;> simp [mul_assoc]
theorem sq_scale (a : V3 α) (s : α) : (scale s a).sq = s^2*a.sq := by
  simp only [sq,scale_dot,dot_scale]; ring
theorem sq_add (a b : V3 α) : (a+b).sq = a.sq+2*a.dot b+b.sq := by
  simp only [sq,dot,add_x,add_y,add_z]; ring
theorem sq_sub (a b : V3 α) : (a-b).sq = a.sq-2*a.dot b+b.sq := by
  simp only [sq,dot,sub_x,sub_y,sub_z]; ring
theorem sq_along (p v : V3 α) (s : α) :
    (p.along v s).sq = p.sq + 2*s*(p.dot v) + s^2*v.sq := by
  rw [along,sq_add,dot_scale,sq_scale]; ring
theorem dist2_symm (a b : V3 α) : a.dist2 b = b.dist2 a := by
  simp only [dist2,sq_sub,dot_symm b a]; ring
theorem along_sub_along (p q a b : V3 α) (s : α) :
    p.along a s - q.along b s = (p-q).along (a-b) s := by
  ext <;> simp [along] <;> ring
theorem sub_along (p q a : V3 α) (s : α) :
    p - q.along a s = (p-q).along (-a) s := by
  ext <;> simp [along] <;> ring
theorem cross_orthogonal (a b : V3 α) :
    (a.cross b).dot a = 0 ∧ (a.cross b).dot b = 0 := by
  constructor <;> simp only [cross,dot] <;> ring
theorem lagrange (a b : V3 α) :
    (a.cross b).sq + (a.dot b)^2 = a.sq*b.sq := by
  simp only [sq,cross,dot]; ring
theorem orient_cyclic (a b c d : V3 α) : orient a b c d = orient a c d b := by
  simp only [orient,cross,dot,sub_x,sub_y,sub_z]; ring

section Order
variable {β : Type} [LinearOrderedCommRing β]
theorem sq_nonneg (a : V3 β) : 0 ≤ a.sq :=
  add_nonneg (add_nonneg (mul_self_nonneg a.x) (mul_self_nonneg a.y)) (mul_self_nonneg a.z)

theorem sq_zero_iff (a : V3 β) : a.sq = 0 ↔ a = 0 := by
  constructor
  · intro h
    unfold sq dot at h
    ext <;> simp only [zero_x,zero_y,zero_z] <;>
      nlinarith [mul_self_nonneg a.x,mul_self_nonneg a.y,mul_self_nonneg a.z]
  · rintro rfl
    simp [sq,dot]

theorem dist2_zero_iff (a b : V3 β) : a.dist2 b = 0 ↔ a = b := by
  rw [dist2,sq_zero_iff]
  constructor
  · intro h
    ext
    · simpa [sub_eq_zero] using congrArg V3.x h
    · simpa [sub_eq_zero] using congrArg V3.y h
    · simpa [sub_eq_zero] using congrArg V3.z h
  · rintro rfl
    ext <;> simp
end Order

noncomputable def real (v : Q3) : R3 := ⟨v.x,v.y,v.z⟩

@[simp] theorem real_x (p : Q3) : p.real.x = p.x := rfl
@[simp] theorem real_y (p : Q3) : p.real.y = p.y := rfl
@[simp] theorem real_z (p : Q3) : p.real.z = p.z := rfl
@[simp] theorem real_zero : (0 : Q3).real = 0 := by ext <;> simp
@[simp] theorem real_add (v w : Q3) : (v+w).real = v.real+w.real := by ext <;> simp
@[simp] theorem real_sub (v w : Q3) : (v-w).real = v.real-w.real := by ext <;> simp
@[simp] theorem real_neg (v : Q3) : (-v).real = -v.real := by ext <;> simp
@[simp] theorem real_scale (s : Rat) (v : Q3) : (scale s v).real = scale (s:ℝ) v.real := by
  ext <;> simp
@[simp] theorem real_along (p v : Q3) (s : Rat) :
    (p.along v s).real = p.real.along v.real s := by simp [along]
@[simp] theorem real_dot (p v : Q3) : (p.dot v : ℝ) = p.real.dot v.real := by simp [dot]
@[simp] theorem real_sq (p : Q3) : (p.sq : ℝ) = p.real.sq := by simp [sq]
@[simp] theorem real_dist2 (p q : Q3) : (p.dist2 q : ℝ) = p.real.dist2 q.real := by
  simp [dist2]
@[simp] theorem real_cross (p q : Q3) : (p.cross q).real = p.real.cross q.real := by
  ext <;> simp [cross,real]
@[simp] theorem real_orient (a b c d : Q3) :
    ((orient a b c d : Rat) : ℝ) = orient a.real b.real c.real d.real := by simp [orient]

end V3
end ProofMotion
