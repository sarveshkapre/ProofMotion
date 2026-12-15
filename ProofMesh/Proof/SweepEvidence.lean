import ProofMesh.Algorithm.SweepEvidence
import ProofMesh.Proof.Sweep
import ProofMesh.Proof.LinearEvidence

namespace ProofMesh.Proof
open Spec Algorithm Linear

private theorem evidence_for_each {α β : Type} (check : α → β → Bool) (P : α → Prop)
    (sound : ∀ a b, check a b = true → P a) (xs : List α) (es : List β)
    (ok : checkEvidence check xs es = true) : ∀ a ∈ xs, P a := by
  induction xs generalizing es with
  | nil => simp
  | cons x xs ih =>
    cases es with
    | nil => simp [checkEvidence] at ok
    | cons e es =>
      simp only [checkEvidence, Bool.and_eq_true] at ok
      obtain ⟨hx, hs⟩ := ok
      simpa only [List.forall_mem_cons] using And.intro (sound x e hx) (ih es hs)

theorem sweep_clear_of_evidence (q : Sweep) (es : List (List (List Rat)))
    (ok : sweepEvidenceClear q es = true) : SweepClear q := by
  unfold SweepClear
  refine evidence_for_each _ (fun a => ∀ b ∈ q.fixed.faces, ¬ CloseDuring q a b) ?_ q.moving.faces es ok
  intro a row hrow
  refine evidence_for_each _ (fun b => ¬ CloseDuring q a b) ?_ q.fixed.faces row hrow
  intro b w hw hab
  exact contradiction_sound _ _ hw ((feasible_correct _).mp ((sweep_pair_correct q a b).mpr hab))

theorem sweep_contact_of_evidence (q : Sweep) (a b : Face)
    (ha : a ∈ q.moving.faces) (hb : b ∈ q.fixed.faces) (x : Fin 7 → Rat)
    (hw : assignmentWorks (sweepSystem q a b) x = true) :
    ¬SweepClear q ∧ ContactAt q a b (x 6) := by
  have hat := sweep_contact_at q a b _ (assignment_satisfies _ _ hw)
  refine ⟨?_, hat⟩
  obtain ⟨u,v,hu,hv,ht,ht',hc⟩ := hat
  exact fun clear => clear a ha b hb ⟨u,v,x 6,hu,hv,ht,ht',hc⟩

end ProofMesh.Proof
