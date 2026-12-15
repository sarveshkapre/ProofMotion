import ProofMotion.Continuous

/-! Exact stop ordering, the shortest common horizon and frame semantics. -/
namespace ProofMotion
open V3
noncomputable section

namespace System

private theorem fold_iff (g : Q3) (as : List Guide) (u : ℝ) (acc : Rat) :
    ((as.foldl (fun p a => if p < a.event g then a.event g else p) acc:Rat):ℝ) ≤ u ↔
      (acc:ℝ) ≤ u ∧ ∀ a ∈ as,(a.event g:ℝ) ≤ u := by
  induction as generalizing acc with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih]
    simp only [List.forall_mem_cons]
    by_cases h : acc < a.event g
    · rw [if_pos h]
      have ha : (acc:ℝ) ≤ a.event g := Rat.cast_le.mpr h.le
      exact ⟨fun e => ⟨ha.trans e.1,e⟩,fun e => e.2⟩
    · rw [if_neg h]
      have ha : (a.event g:ℝ) ≤ acc := Rat.cast_le.mpr (le_of_not_gt h)
      exact ⟨fun e => ⟨e.1,ha.trans e.1,e.2⟩,fun e => ⟨e.1,e.2.2⟩⟩

theorem horizon_iff (w : System) (u : ℝ) :
    (w.lastEvent:ℝ) ≤ u ↔ 0 ≤ u ∧ ∀ a ∈ w.guides, (a.event w.field:ℝ) ≤ u := by
  simpa only [lastEvent,Rat.cast_zero] using fold_iff w.field w.guides u 0

/-- In particular, using any earlier horizon cuts off at least one slider. -/
theorem all_stopped_iff {w : System} (h : w.Valid) {t : ℝ} (ht : 0 ≤ t) :
    (∀ a ∈ w.guides, a.position w.field t = a.stop.real) ↔
      Real.sqrt w.lastEvent ≤ t := by
  rw [Real.sqrt_le_iff, horizon_iff]
  exact ⟨fun hf => ⟨ht,_root_.sq_nonneg _, fun a ha =>
      (a.reaches_iff (h.2 a ha) _).mp (hf a ha)⟩,
    fun hf a ha => (a.reaches_iff (h.2 a ha) _).mpr (hf.2.2 a ha)⟩

theorem allAt_iff {w : System} (h : w.Valid) {s : Rat} (hs : 0 ≤ s) :
    w.allAt s = true ↔ ∀ a ∈ w.guides, a.arrival w.field = Real.sqrt s := by
  simp only [allAt,List.all_eq_true,decide_eq_true_eq]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  refine ⟨fun hh => by rw [Guide.arrival,hh],fun hh => ?_⟩
  have he := congrArg (fun t : ℝ => t^2) hh
  dsimp only at he
  rw [Guide.arrival_sq (h.2 a ha),Real.sq_sqrt (Rat.cast_nonneg.mpr hs)] at he
  exact Rat.cast_injective he

def positions (w : System) (t : ℝ) : List R3 :=
  w.guides.map fun a => a.position w.field t

theorem map_at (w : System) (s : Rat) :
    (w.atSq s).map real = w.guides.map (fun a => a.center w.field s) := by
  simp [atSq,List.map_map,Function.comp_def]

theorem atSq_exact (w : System) {s : Rat} (hs : 0 ≤ s) :
    (w.atSq s).map real = w.positions (Real.sqrt s) := by
  rw [map_at]
  simp [positions,Guide.position,Real.sq_sqrt (Rat.cast_nonneg.mpr hs)]

end System

namespace Clock

def time (c : Clock) (i : Nat) : ℝ :=
  Real.sqrt c.unitSq * ((c.offset:ℝ)+c.step*i)

theorem stamp_exact {c : Clock} (h : 0 ≤ c.unitSq) (i : Nat) :
    (c.stamp i:ℝ) = c.time i ^ 2 := by
  rw [time,mul_pow,Real.sq_sqrt (Rat.cast_nonneg.mpr h)]
  simp [stamp]
  ring

theorem stamp_nonneg {c : Clock} (h : 0 ≤ c.unitSq) (i : Nat) :
    0 ≤ c.stamp i := by
  rw [← Rat.cast_nonneg (K:=ℝ),stamp_exact h]
  exact _root_.sq_nonneg _

theorem sample_exact {c : Clock} (h : 0 ≤ c.unitSq) (w : System) (i : Nat) :
    (w.atSq (c.stamp i)).map real = w.positions (c.time i) := by
  rw [System.map_at,stamp_exact h]
  rfl

theorem frames_exact {c : Clock} (h : 0 ≤ c.unitSq) (w : System) (n : Nat) :
    (c.frames w n).map (List.map real) =
    (List.range n).map (fun i => w.positions (c.time i)) := by
  simp only [frames,List.map_map,Function.comp_def,sample_exact h]

end Clock
end
end ProofMotion
