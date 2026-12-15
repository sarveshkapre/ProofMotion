import ProofMotion.Guides

/-!
Exact continuous collision detection. No discretization, no speed threshold,
and no assumed arrival order. The second branch matters when one slider
has stopped while the other is still moving.
-/
namespace ProofMotion
open V3
noncomputable section

namespace Guide
variable {a b : Guide} {g : Q3}

def gap (a b : Guide) (g : Q3) (s : ℝ) : ℝ :=
  (a.center g s).dist2 (b.center g s)

def Clear (a b : Guide) (g : Q3) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ((a.radius:ℝ)+b.radius)^2 <
    (a.position g t).dist2 (b.position g t)

private theorem ordered_min (ha : a.valid g = true) (hb : b.valid g = true)
    (hab : a.event g ≤ b.event g) :
    0 ≤ a.orderedClosest b g ∧
      ∀ s : ℝ, 0 ≤ s → a.gap b g (a.orderedClosest b g) ≤ a.gap b g s := by
  let i := closest (a.start-b.start) (a.rate g-b.rate g) 0 (a.event g)
  let j := closest (a.stop-b.start) (-(b.rate g)) (a.event g) (b.event g)
  have hA := event_pos_real ha
  have hAB : (a.event g : ℝ) ≤ b.event g := Rat.cast_le.mpr hab
  have m1 : Minimizes (a.start.real-b.start.real) ((a.rate g).real-(b.rate g).real)
      0 (a.event g) i := by
    simpa only [real_sub,Rat.cast_zero] using
      closest_correct (a.start-b.start) (a.rate g-b.rate g) (event_pos ha).le
  have m2 : Minimizes (a.stop.real-b.start.real) (-(b.rate g).real)
      (a.event g) (b.event g) j := by
    simpa only [real_sub,real_neg] using
      closest_correct (a.stop-b.start) (-(b.rate g)) hab
  have one (s : ℝ) (h : s ≤ a.event g) : a.gap b g s =
      ((a.start.real-b.start.real).along ((a.rate g).real-(b.rate g).real) s).sq := by
    rw [gap,center_left ha h,center_left hb (h.trans hAB),dist2,along_sub_along]
  have two (s : ℝ) (l : (a.event g:ℝ) ≤ s) (h : s ≤ b.event g) : a.gap b g s =
      ((a.stop.real-b.start.real).along (-(b.rate g).real) s).sq := by
    rw [gap,center_right l,center_left hb h,dist2,sub_along]
  have halves (s : ℝ) (hs : 0 ≤ s) :
      a.gap b g i ≤ a.gap b g s ∨ a.gap b g j ≤ a.gap b g s := by
    rcases le_total s (a.event g:ℝ) with l|l
    · left
      rw [one _ m1.2.1,one s l]
      exact m1.2.2 s hs l
    · right
      have h (u : ℝ) (lo : (a.event g:ℝ) ≤ u) (hi : u ≤ b.event g) :
          a.gap b g j ≤ a.gap b g u := by
        rw [two _ m2.1 m2.2.1,two u lo hi]
        exact m2.2.2 u lo hi
      rcases le_total s (b.event g:ℝ) with u|u
      · exact h s l u
      · have e : a.gap b g s = a.gap b g (b.event g) := by
          rw [gap,center_right l,center_right u,gap,center_right hAB,center_right le_rfl]
        rw [e]
        exact h _ hAB le_rfl
  change 0 ≤ (if (a.sample g i).dist2 (b.sample g i) ≤ (a.sample g j).dist2 (b.sample g j)
    then i else j) ∧ _
  have cast (s : Rat) :
      (((a.sample g s).dist2 (b.sample g s) : Rat):ℝ) = a.gap b g s := by
    simp only [real_dist2,sample_real,gap]
  by_cases hc : (a.sample g i).dist2 (b.sample g i) ≤ (a.sample g j).dist2 (b.sample g j)
  · have hi : a.orderedClosest b g = i := if_pos hc
    have h : a.gap b g i ≤ a.gap b g j := by
      rw [← cast,← cast]
      exact Rat.cast_le.mpr hc
    rw [if_pos hc,hi]
    exact ⟨Rat.cast_nonneg.mp m1.1, fun s hs => (halves s hs).elim id (le_trans h)⟩
  · have hj : a.orderedClosest b g = j := if_neg hc
    have h : a.gap b g j ≤ a.gap b g i := by
      rw [← cast,← cast]
      exact Rat.cast_le.mpr (le_of_not_ge hc)
    rw [if_neg hc,hj]
    exact ⟨Rat.cast_nonneg.mp (hA.le.trans m2.1),
      fun s hs => (halves s hs).elim (le_trans h) id⟩

theorem closest_exact (ha : a.valid g = true) (hb : b.valid g = true) :
    0 ≤ a.closestSqTime b g ∧
      ∀ s : ℝ, 0 ≤ s → a.gap b g (a.closestSqTime b g) ≤ a.gap b g s := by
  unfold closestSqTime
  split
  · exact ordered_min ha hb ‹_›
  next h =>
    have hh := ordered_min hb ha (le_of_not_ge h)
    refine ⟨hh.1,fun s hs => ?_⟩
    simpa only [gap,dist2_symm (b.center _ _)] using hh.2 s hs

theorem witness_exact (ha : a.valid g = true) (hb : b.valid g = true) :
    let t := Real.sqrt (a.closestSqTime b g)
    (a.minDist2 b g:ℝ) = (a.position g t).dist2 (b.position g t) := by
  dsimp only [minDist2]
  rw [real_dist2,sample_time a g (closest_exact ha hb).1,
      sample_time b g (closest_exact ha hb).1]

theorem minimum_exact (ha : a.valid g = true) (hb : b.valid g = true) (t : ℝ) :
    (a.minDist2 b g:ℝ) ≤ (a.position g t).dist2 (b.position g t) := by
  simp only [minDist2,real_dist2,sample_real]
  exact (closest_exact ha hb).2 (t^2) (_root_.sq_nonneg _)

theorem clear_iff (ha : a.valid g = true) (hb : b.valid g = true) :
    a.clear b g = true ↔ a.Clear b g := by
  rw [clear,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_mul,Rat.cast_add,← pow_two]
  refine ⟨fun h t _ => h.trans_le (minimum_exact ha hb t),fun h => ?_⟩
  rw [witness_exact ha hb]
  exact h _ (Real.sqrt_nonneg _)

theorem contact_witness (ha : a.valid g = true) (hb : b.valid g = true)
    (hit : a.clear b g = false) :
    let t := Real.sqrt (a.closestSqTime b g)
    0 ≤ t ∧ (a.position g t).dist2 (b.position g t) ≤ ((a.radius:ℝ)+b.radius)^2 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  have hn : ¬ (a.radius+b.radius)*(a.radius+b.radius) < a.minDist2 b g := by
    simpa [clear] using hit
  have he := Rat.cast_le (K:=ℝ) |>.mpr (le_of_not_gt hn)
  rw [witness_exact ha hb,Rat.cast_mul,Rat.cast_add,← pow_two] at he
  exact he
end Guide

namespace System
def Valid (w : System) : Prop := w.guides ≠ [] ∧ ∀ a ∈ w.guides, a.valid w.field = true

def Certified (w : System) : Prop := w.Valid ∧
  w.guides.Pairwise (fun a b => a.Clear b w.field)

theorem valid_iff (w : System) : w.valid = true ↔ w.Valid := by
  simp [valid,Valid,List.all_eq_true]

private theorem pairwise_iff (g : Q3) (xs : List Guide)
    (h : ∀ a ∈ xs, a.valid g = true) :
    clearPairs g xs = true ↔ xs.Pairwise (fun a b => a.Clear b g) := by
  induction xs with
  | nil => simp [clearPairs]
  | cons a bs ih =>
    have ha := h a (by simp)
    have hb : ∀ b ∈ bs,b.valid g = true := fun b m => h b (by simp [m])
    rw [clearPairs,Bool.and_eq_true,List.all_eq_true,List.pairwise_cons,ih hb]
    exact and_congr (forall_congr' fun b => forall_congr' fun m => Guide.clear_iff ha (hb b m)) Iff.rfl

/-- Exact decision for all unordered pairs and all nonnegative real times. -/
theorem safe_iff (w : System) : w.safe = true ↔ w.Certified := by
  rw [safe,Bool.and_eq_true,valid_iff,Certified]
  exact and_congr_right fun h => pairwise_iff w.field w.guides h.2

end System
end
end ProofMotion
