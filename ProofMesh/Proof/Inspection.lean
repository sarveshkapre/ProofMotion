import ProofMesh.Spec.Inspection
import ProofMesh.Proof.Inspect
import ProofMesh.Proof.Plane
import Mathlib.Data.List.Permutation
namespace ProofMesh.Proof
open Spec Algorithm

theorem topology_of_cycles (m : Mesh) (cycles : Array (List Nat)) (h : TopologyEvidence m cycles) :
    ClosedManifold m := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro v hv
  obtain ⟨hp, hl, he⟩ := h.2.2.2 v hv
  exact ⟨_, List.mem_permutations.mpr hp, hl, he⟩

def accepts (m : Mesh) (ds : List Dimension) (cycles : Array (List Nat))
    (planes : List (List Plane)) : Bool :=
  decide (0 < m.denominator) && indices m && nondegenerate m &&
    decide (TopologyEvidence m cycles) && tableChecks m m.faces planes &&
    decide (∀ d ∈ ds, ExtentWithin m d)

theorem accepts_sound (m : Mesh) (ds : List Dimension) (cycles : Array (List Nat))
    (planes : List (List Plane)) (h : accepts m ds cycles planes = true) : Certified m ds := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,hi⟩,hn⟩,ht⟩,hs⟩,hd⟩ := h
  exact ⟨hp, (indices_correct _).mp hi, (nondegenerate_correct _).mp hn,
    topology_of_cycles _ _ ht, table_sound _ _ _ hs, hd⟩
end ProofMesh.Proof
