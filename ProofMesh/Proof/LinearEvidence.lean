import ProofMesh.Algorithm.LinearEvidence
import Mathlib.Tactic
namespace ProofMesh.Linear

private theorem plus_value {n : Nat} (a b : Row n) (x : Fin n → ℝ) :
    (plus a b).value x = a.value x + b.value x := by
  simp only [Row.value,plus,Rat.cast_add,add_mul,Finset.sum_add_distrib]
  ring

private theorem weighted_value {n : Nat} (s : Rat) (a : Row n) (x : Fin n → ℝ) :
    (weighted s a).value x = s * a.value x := by
  simp [Row.value,weighted,mul_add,Finset.mul_sum,mul_assoc]

private theorem nonnegative_combination {n : Nat} (rs : List (Row n)) (w : List Rat) (x : Fin n → ℝ)
    (h : ∀ r ∈ rs, 0 ≤ r.value x) (hw : ∀ s ∈ w, 0 ≤ s) : 0 ≤ (foldWeights (rs.zip w)).value x := by
  induction rs generalizing w with
  | nil => simp [foldWeights,Row.value]
  | cons r rs ih =>
    cases w with
    | nil => simp [foldWeights,Row.value]
    | cons c w =>
      simp only [List.zip_cons_cons,foldWeights,plus_value,weighted_value]
      exact add_nonneg (mul_nonneg (by exact_mod_cast (hw c (by simp))) (h r (by simp)))
        (ih w (fun r hr => h r (by simp [hr])) (fun s hs => hw s (by simp [hs])))

theorem contradiction_sound {n : Nat} (rs : List (Row n)) (w : List Rat)
    (h : combinationInvalidates rs w = true) : ¬Feasible rs := by
  obtain ⟨hw,hc,hb⟩ := of_decide_eq_true h
  rintro ⟨x,hx⟩
  have hn := nonnegative_combination rs w x hx hw
  simp only [Row.value,hc,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at hn
  exact (not_lt_of_ge hn) (by exact_mod_cast hb)

theorem assignment_satisfies {n : Nat} (rs : List (Row n)) (x : Fin n → Rat)
    (h : assignmentWorks rs x = true) : ∀ r ∈ rs, 0 ≤ r.value (fun i => (x i : ℝ)) := by
  intro r hr
  have hx := of_decide_eq_true (List.all_eq_true.mp h r hr)
  unfold Row.value
  have hc : (0 : ℝ) ≤ ((r.bias + ∑ i, r.coef i * x i : Rat) : ℝ) := by exact_mod_cast hx
  push_cast at hc
  exact hc

theorem assignment_sound {n : Nat} (rs : List (Row n)) (x : Fin n → Rat)
    (h : assignmentWorks rs x = true) : Feasible rs :=
  ⟨_, assignment_satisfies rs x h⟩

end ProofMesh.Linear
