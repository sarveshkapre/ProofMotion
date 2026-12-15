import ProofMesh.Algorithm.Sweep
import ProofMesh.Proof.Linear
import Mathlib.Tactic
namespace ProofMesh.Proof
open Spec Algorithm Linear

private abbrev Y := Fin 7 → ℝ
private def ua (x : Y) : Weights := ⟨x 0,x 1,x 2⟩
private def vb (x : Y) : Weights := ⟨x 3,x 4,x 5⟩
private def pack (u v : Weights) (t : ℝ) : Y := ![u.a,u.b,u.c,v.a,v.b,v.c,t]

private theorem unit_val (i : Fin 7) (x : Y) : (sweepUnit i).value x = x i := by
  classical
  simp [Row.value,sweepUnit,apply_ite Rat.cast,ite_mul]

private theorem flip_val (r : Row 7) (b : Rat) (x : Y) :
    (sweepFlip r b).value x = (b:ℝ)-r.value x := by
  simp [Row.value,sweepFlip,Finset.sum_neg_distrib]
  ring

private theorem sumA (x : Y) : sweepSumA.value x = x 0+x 1+x 2-1 := by
  simp [sweepSumA,Row.value,Fin.sum_univ_succ]; ring
private theorem sumB (x : Y) : sweepSumB.value x = x 3+x 4+x 5-1 := by
  simp [sweepSumB,Row.value,Fin.sum_univ_succ]; ring_nf; rfl

private theorem spread_val (q : Sweep) (a b : Face) (k : Axis) (x : Y) :
    (spread q a b k).value x = location q.moving a (ua x) k / q.moving.denominator +
     x 6 * q.travel.component k - location q.fixed b (vb x) k / q.fixed.denominator := by
  simp [spread,Row.value,location,mix,ua,vb,Fin.sum_univ_succ,div_eq_mul_inv]
  ring_nf
  rfl

private theorem bumped (q : Sweep) (a b : Face) (k : Axis) (x : Y) :
    ({spread q a b k with bias := q.tolerance} : Row 7).value x = q.tolerance + (spread q a b k).value x := by
  simp [Row.value,spread]

private theorem constraints (q : Sweep) (a b : Face) (x : Y) :
    (∀ r ∈ sweepSystem q a b, 0 ≤ r.value x) ↔
    (ua x).InSimplex ∧ (vb x).InSimplex ∧ 0 ≤ x 6 ∧ x 6 ≤ 1 ∧
      (∀ k, |(spread q a b k).value x| ≤ (q.tolerance : ℝ)) := by
  simp only [sweepSystem,List.forall_mem_append,List.forall_mem_ofFn_iff]
  simp [unit_val,flip_val,sumA,sumB,bumped]
  constructor
  · rintro ⟨⟨⟨hn,ht⟩,ha,ha',hb,hb'⟩,hx,hx',hy,hy',hz,hz'⟩
    refine ⟨⟨hn 0,hn 1,hn 2,?_⟩,⟨hn 3,hn 4,hn 5,?_⟩,hn 6,ht,?_⟩
    · change x 0+x 1+x 2=1
      linarith
    · change x 3+x 4+x 5=1
      linarith
    · intro k
      cases k <;> apply abs_le.mpr <;> constructor <;> linarith
  · rintro ⟨⟨ha,hb,hc,hs⟩,⟨hd,he,hf,hr⟩,ht,ht',hall⟩
    change x 0+x 1+x 2=1 at hs
    change x 3+x 4+x 5=1 at hr
    have hn (j : Fin 7) : 0 ≤ x j := by
      fin_cases j <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf | exact ht
    obtain ⟨hx,hx'⟩ := abs_le.mp (hall .x)
    obtain ⟨hy,hy'⟩ := abs_le.mp (hall .y)
    obtain ⟨hz,hz'⟩ := abs_le.mp (hall .z)
    exact ⟨⟨⟨hn,ht'⟩,by linarith,by linarith,by linarith,by linarith⟩,
      by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem sweep_contact_at (q : Sweep) (a b : Face) (x : Fin 7 → ℝ)
    (h : ∀ r ∈ sweepSystem q a b, 0 ≤ r.value x) : ContactAt q a b (x 6) := by
  obtain ⟨hu,hv,ht,ht',hc⟩ := (constraints q a b x).mp h
  exact ⟨ua x,vb x,hu,hv,ht,ht',fun k => by simpa only [spread_val] using hc k⟩

theorem sweep_pair_correct (q : Sweep) (a b : Face) :
    feasible (sweepSystem q a b) = true ↔ CloseDuring q a b := by
  rw [feasible_correct]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hu,hv,ht,ht',hc⟩ := (constraints _ _ _ _).mp hx
    exact ⟨ua x,vb x,x 6,hu,hv,ht,ht',fun k => by simpa only [spread_val] using hc k⟩
  · rintro ⟨u,v,t,hu,hv,ht,ht',hc⟩
    refine ⟨pack u v t,(constraints _ _ _ _).mpr ⟨hu,hv,ht,ht',?_⟩⟩
    intro k
    rw [spread_val]
    exact hc k

theorem sweep_clear_correct (q : Sweep) : sweepClear q = true ↔ SweepClear q := by
  have flip (b : Bool) : (b=false) ↔ ¬ b=true := by cases b <;> simp
  simp only [sweepClear,List.all_eq_true,Bool.not_eq_true',flip,sweep_pair_correct,SweepClear]
end ProofMesh.Proof
