import ProofMotion.Grid
import ProofMotion.Clock
import Mathlib.Data.Nat.Sqrt

namespace ProofMotion.Grid

theorem lower_iff {s : Rat} (hs : 0 ≤ s) (k : Nat) :
    k ≤ rootFloor s ↔ (k:ℝ)^2 ≤ (s:ℝ) := by
  have hd : 0 < s.den := Nat.pos_of_ne_zero s.den_nz
  have hc : (s.num.natAbs:ℝ) = (s.num:ℝ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : Int => (z:ℝ)) (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hs))
  rw [rootFloor,Nat.le_sqrt',Nat.le_div_iff_mul_le hd,Rat.cast_def,
      le_div_iff₀ (Nat.cast_pos.mpr hd),← hc]
  norm_cast

theorem floor_exact {s : Rat} (hs : 0 ≤ s) (k : Nat) :
    (before s k:ℝ) ≤ Real.sqrt s*k ∧ Real.sqrt s*k < (before s k:ℝ)+1 := by
  have hp : 0 ≤ s*k*k := by positivity
  have hx := (lower_iff hp _).mp (le_refl (rootFloor _))
  have hy : ((s*k*k:Rat):ℝ) < ((rootFloor (s*k*k)+1:Nat):ℝ)^2 :=
    lt_of_not_ge (fun h => (Nat.not_succ_le_self _) ((lower_iff hp _).mpr h))
  have he : (Real.sqrt s*(k:ℝ))^2 = ((s*k*k:Rat):ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Rat.cast_nonneg.mpr hs)]
    simp [pow_two,mul_assoc]
  have hn : 0 ≤ Real.sqrt s*(k:ℝ) := by positivity
  rw [← he] at hx hy
  simp only [before,Nat.cast_add,Nat.cast_one] at *
  constructor <;> nlinarith

theorem nearest_bounds {s : Rat} (hs : 0 ≤ s) (k : Nat) :
    (nearest s k:ℝ)-1/2 ≤ Real.sqrt s*k ∧
    Real.sqrt s*k < (nearest s k:ℝ)+1/2 := by
  obtain ⟨hl,hu⟩ := floor_exact hs (2*k)
  have lo : 2*nearest s k ≤ before s (2*k)+1 := by unfold nearest; omega
  have hi : before s (2*k) ≤ 2*nearest s k := by unfold nearest; omega
  have lo' : 2*(nearest s k:ℝ) ≤ (before s (2*k):ℝ)+1 := by exact_mod_cast lo
  have hi' : (before s (2*k):ℝ) ≤ 2*(nearest s k:ℝ) := by exact_mod_cast hi
  push_cast at hl hu
  constructor <;> linarith

theorem nearest_minimizes {s : Rat} (hs : 0 ≤ s) (k j : Nat) :
    |Real.sqrt s*k-(nearest s k:ℝ)| ≤ |Real.sqrt s*k-(j:ℝ)| := by
  obtain ⟨hl,hu⟩ := nearest_bounds hs k
  rcases lt_trichotomy j (nearest s k) with h|h|h
  · have he : (j:ℝ)+1 ≤ (nearest s k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_le]; constructor <;> linarith [le_abs_self (Real.sqrt s*k-(j:ℝ))]
  · rw [h]
  · have he : (nearest s k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_le]; constructor <;> linarith [neg_le_abs (Real.sqrt s*k-(j:ℝ))]

theorem first_grid_point {s : Rat} (hs : 0 ≤ s) (k j : Nat) :
    atOrAfter s k ≤ j ↔ Real.sqrt s*k ≤ (j:ℝ) := by
  obtain ⟨hl,hu⟩ := floor_exact hs k
  have he : (Real.sqrt s*(k:ℝ))^2 = ((s*k*k:Rat):ℝ) := by
    rw [mul_pow,Real.sq_sqrt (Rat.cast_nonneg.mpr hs)]
    simp [pow_two,mul_assoc]
  have hn : 0 ≤ Real.sqrt s*(k:ℝ) := by positivity
  simp only [atOrAfter]
  split
  next eq =>
    have hx : (before s k:ℝ)^2 = ((s*k*k:Rat):ℝ) := by
      rw [← eq]; simp [pow_two]
    rw [show Real.sqrt s*k = (before s k:ℝ) by nlinarith]
    exact Nat.cast_le.symm
  next ne =>
    have hlt : (before s k:ℝ) < Real.sqrt s*k := by
      refine lt_of_le_of_ne hl (fun hy => ne ?_)
      apply Rat.cast_injective (α:=ℝ)
      rw [← he,← hy]
      simp [pow_two]
    constructor
    · intro h
      exact hu.le.trans (by exact_mod_cast h)
    · intro h
      exact Nat.succ_le_of_lt (by exact_mod_cast hlt.trans_le h)
end ProofMotion.Grid
