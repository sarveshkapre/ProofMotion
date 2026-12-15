import ProofMesh.Algorithm.Contact
import ProofMesh.Proof.Linear
import Mathlib.Tactic
namespace ProofMesh.Proof
open Linear Algorithm Spec

private abbrev X := Fin 6 → ℝ
private def leftW (x : X) : Weights := ⟨x 0,x 1,x 2⟩
private def rightW (x : X) : Weights := ⟨x 3,x 4,x 5⟩
private def total (w : Weights) := w.a + w.b + w.c
private def scale (w : Weights) (s : ℝ) : Weights := ⟨w.a*s,w.b*s,w.c*s⟩
private def joinW (u v : Weights) : X := ![u.a,u.b,u.c,v.a,v.b,v.c]

private theorem unit_value (i : Fin 6) (c : Rat) (x : X) :
    (unitRow i c).value x = c + x i := by
  classical
  simp [Row.value,unitRow,apply_ite Rat.cast,ite_mul]

private theorem neg_value (r : Row 6) (x : X) :
    (opposite r).value x = -r.value x := by
  simp [Row.value,opposite,Finset.sum_neg_distrib,add_comm]

private theorem balance_value (x : X) :
    balanceRow.value x = total (leftW x) - total (rightW x) := by
  simp [Row.value,balanceRow,Fin.sum_univ_succ,leftW,rightW,total]
  ring_nf
  rfl

private theorem position_value (m : Mesh) (f g : Face) (k : Axis) (x : X) :
    (positionRow m f g k).value x = location m f (leftW x) k - location m g (rightW x) k := by
  simp [Row.value,positionRow,Fin.sum_univ_succ,leftW,rightW,location,mix]
  ring_nf
  rfl

private theorem system_iff (m : Mesh) (f g : Face) (i : Fin 6) (x : X) :
    (∀ r ∈ badSystem m f g i, 0 ≤ r.value x) ↔
    (∀ j, 0 ≤ x j) ∧ 1 ≤ x i ∧ total (leftW x) = total (rightW x) ∧
      (∀ k, location m f (leftW x) k = location m g (rightW x) k) := by
  simp only [badSystem,List.forall_mem_append,List.forall_mem_ofFn_iff]
  simp [unit_value,neg_value,balance_value,position_value]
  constructor
  · rintro ⟨⟨h,hw⟩, h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
    exact ⟨h,by linarith,by linarith,fun k => by cases k <;> linarith⟩
  · rintro ⟨h,hw,ht,hp⟩
    exact ⟨⟨h,hw⟩,ht.ge,ht.le,(hp .x).ge,
      (hp .x).le,(hp .y).ge,(hp .y).le,(hp .z).ge,(hp .z).le⟩

private theorem loc_scale (m : Mesh) (f : Face) (w : Weights) (s : ℝ) (k : Axis) :
    location m f (scale w s) k = location m f w k * s := by
  unfold location mix scale
  ring

private theorem supported_iff (f g : Face) (u v : Weights) :
    SupportedOn f g u ∧ SupportedOn g f v ↔ ∀ i, outside f g i = true → joinW u v i = 0 := by
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,hd,he,hf⟩ i
    fin_cases i
    all_goals intro hh
    all_goals first | exact ha (of_decide_eq_true hh) | exact hb (of_decide_eq_true hh) | exact hc (of_decide_eq_true hh) | exact hd (of_decide_eq_true hh) | exact he (of_decide_eq_true hh) | exact hf (of_decide_eq_true hh)
  · intro h
    exact ⟨⟨fun t => h 0 (decide_eq_true t), fun t => h 1 (decide_eq_true t),
             fun t => h 2 (decide_eq_true t)⟩,
           ⟨fun t => h 3 (decide_eq_true t), fun t => h 4 (decide_eq_true t),
             fun t => h 5 (decide_eq_true t)⟩⟩

private theorem join_scaled (x : X) (s : ℝ) (i : Fin 6) :
    joinW (scale (leftW x) s) (scale (rightW x) s) i = x i * s := by
  fin_cases i <;> rfl

private theorem simplex_scale (w : Weights) (hn : 0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c)
    (hs : 0 < total w) : (scale w (total w)⁻¹).InSimplex := by
  refine ⟨mul_nonneg hn.1 (inv_nonneg.mpr hs.le),mul_nonneg hn.2.1 (inv_nonneg.mpr hs.le),
    mul_nonneg hn.2.2 (inv_nonneg.mpr hs.le),?_⟩
  change w.a * _ + w.b * _ + w.c * _ = 1
  rw [← add_mul,← add_mul]
  exact mul_inv_cancel₀ hs.ne'

private theorem feasibility_iff_bad (m : Mesh) (f g : Face) :
    (∃ i, outside f g i = true ∧ Feasible (badSystem m f g i)) ↔ ¬ProperContact m f g := by
  constructor
  · rintro ⟨i,ho,x,hx⟩ properH
    obtain ⟨hn,hi,ht,hp⟩ := (system_iff _ _ _ _ _).mp hx
    have hpos : 0 < total (leftW x) := by
      simp only [total,leftW,rightW] at ht ⊢
      have casesI : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
      rcases casesI with rfl|rfl|rfl|rfl|rfl|rfl <;> linarith [hn 0,hn 1,hn 2,hn 3,hn 4,hn 5]
    let s := (total (leftW x))⁻¹
    have hL : (scale (leftW x) s).InSimplex :=
      simplex_scale _ ⟨hn 0,hn 1,hn 2⟩ hpos
    have hR : (scale (rightW x) s).InSimplex := by
      dsimp [s]
      rw [ht]
      exact simplex_scale _ ⟨hn 3,hn 4,hn 5⟩ (ht ▸ hpos)
    have hsup := properH _ _ hL hR (fun k => by rw [loc_scale,loc_scale,hp])
    have hz := (supported_iff _ _ _ _).mp hsup i ho
    rw [join_scaled] at hz
    exact (mul_pos (by linarith : 0 < x i) (inv_pos.mpr hpos)).ne' hz
  · intro hbad
    unfold ProperContact at hbad
    push_neg at hbad
    obtain ⟨u,v,hu,hv,pos,bad⟩ := hbad
    have problem : ¬∀ i, outside f g i = true → joinW u v i = 0 := fun h =>
      let hs := (supported_iff _ _ _ _).mpr h; bad hs.1 hs.2
    push_neg at problem
    obtain ⟨i,ho,hne⟩ := problem
    have hn (j : Fin 6) : 0 ≤ joinW u v j := by
      fin_cases j <;> first | exact hu.1 | exact hu.2.1 | exact hu.2.2.1 | exact hv.1 | exact hv.2.1 | exact hv.2.2.1
    have hi : 0 < joinW u v i := lt_of_le_of_ne (hn _) (Ne.symm hne)
    let s := (joinW u v i)⁻¹
    let x : X := fun j => joinW u v j * s
    have hl : leftW x = scale u s := rfl
    have hr : rightW x = scale v s := rfl
    refine ⟨i,ho,x,(system_iff _ _ _ _ _).mpr ⟨fun j => mul_nonneg (hn j) (inv_nonneg.mpr hi.le),?_,?_,?_⟩⟩
    · exact le_of_eq (mul_inv_cancel₀ hi.ne').symm
    · rw [hl,hr]
      simp only [total,scale,← add_mul,hu.2.2.2,hv.2.2.2]
    · intro k
      rw [hl,hr,loc_scale,loc_scale,pos]

theorem proper_correct (m : Mesh) (f g : Face) :
    proper m f g = true ↔ ProperContact m f g := by
  classical
  rw [← not_iff_not]
  rw [← feasibility_iff_bad]
  simp only [proper,List.all_eq_true,List.forall_mem_ofFn_iff,id_eq,Bool.or_eq_true,Bool.not_eq_true']
  push_neg
  have flip (b : Bool) : (¬b=false) ↔ b=true := by cases b <;> simp
  simp only [flip,feasible_correct]
end ProofMesh.Proof

namespace ProofMesh.Proof
open Spec Algorithm

instance contactDecider (m : Mesh) (f g : Face) : Decidable (ProperContact m f g) :=
  decidable_of_iff (proper m f g = true) (proper_correct _ _ _)

def embeddedDecision (m : Mesh) : Bool := decide (m.faces.Pairwise (ProperContact m))

theorem embeddedDecision_correct (m : Mesh) : embeddedDecision m = true ↔ Embedded m := decide_eq_true_iff
end ProofMesh.Proof
