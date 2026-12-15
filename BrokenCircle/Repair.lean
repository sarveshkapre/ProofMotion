import BrokenCircle.Proof
import ProofMotion.DesignProof

/-! The inverse edit leaves the new angle intact and advances the
release by precisely the remaining distance at the intended finish. -/
namespace BrokenCircle
open ProofMotion V3
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000

theorem fix_coordinate :
    fixed.start = (⟨-272/353,-14/25,128/353⟩ : Q3) ∧ fixed.stop = displaced.stop ∧
    fixed.start ≠ original.start ∧ fixed.start ≠ displaced.start := by decide +kernel

theorem repaired_by_solver : restored = changed.synchronize early := by decide +kernel
theorem restored_safe : restored.Certified := (System.safe_iff _).mp (by decide +kernel)
theorem restored_sync : ∀ a ∈ restored.guides, a.arrival gravity = Real.sqrt early := by
  rw [repaired_by_solver]
  exact (System.synchronized changed_safe.1 (by decide +kernel)).2

theorem correction :
    fixed.start - displaced.start = displaced.stop - displaced.sample gravity early ∧
    fixed.start.dist2 displaced.start = 1089/141200 ∧
    fixed.rate gravity = displaced.rate gravity := by
  refine ⟨Guide.move_by_remaining displaced_valid (by decide +kernel),?_,
    Guide.retimed_rate displaced_valid (by decide +kernel)⟩
  decide +kernel

theorem fixed_distance :
    let mm := 1000*Real.sqrt (fixed.start.real.dist2 displaced.start.real)
    8782/100 < mm ∧ mm < 87821/1000 := by
  have h := left_millimetres
  rw [← Guide.sample_time displaced gravity (show 0 ≤ early by decide +kernel)] at h
  dsimp only at h ⊢
  rw [← real_dist2] at h
  rw [← real_dist2,correction.2.1]
  change 8782/100 < 1000*Real.sqrt (displaced.remaining2 gravity early) ∧
    1000*Real.sqrt (displaced.remaining2 gravity early) < 87821/1000 at h
  rwa [at_four.2] at h

theorem return_to_circle :
    ∀ a ∈ restored.guides, ∀ s : ℝ, s ≤ early →
    InRing (a.center gravity s-a.stop.real) (1-981*s/400) := by
  intro a ha s hs
  have ht : a.event gravity = early :=
    (show ∀ a ∈ restored.guides, a.event gravity = early by decide +kernel) a ha
  have hy : a.start.y = a.stop.y :=
    (show ∀ a ∈ restored.guides, a.start.y = a.stop.y by decide +kernel) a ha
  have hv : a.valid gravity = true := restored_safe.1.2 _ ha
  rw [← (radii s).1,← ht]
  exact Guide.on_circle (g:=981/100) hv hy (show s ≤ (a.event gravity:ℝ) by rwa [ht])
end BrokenCircle
