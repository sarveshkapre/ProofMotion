import ProofMesh.Algorithm.FaceTree
import ProofMesh.Proof.Inspection
import ProofMesh.Proof.Topology
import ProofMesh.Proof.Contact

namespace ProofMesh.Proof
open Algorithm Spec

private abbrev Across (m : Mesh) (l r : FaceTree) :=
  ∀ a ∈ l.faces, ∀ b ∈ r.faces, ProperContact m a b

private theorem gap_sound (m : Mesh) (p : Plane) (a b : FaceTree)
    (ha : StrictSide m p a) (hb : StrictSide m p.flip b) : Across m a b := by
  intro f hf g hg
  apply plane_sound m p f g
  apply decide_eq_true
  exact ⟨fun i hi => ⟨le_of_lt (ha f hf i hi), fun _ => ha f hf i hi⟩,
         fun i hi => ⟨le_of_lt (hb g hg i hi), fun _ => hb g hg i hi⟩⟩

private theorem cross_sound (m : Mesh) (e : CrossEvidence) (a b : FaceTree)
    (h : crossChecks m e a b = true) : Across m a b := by
  induction e generalizing a b with
  | gap p =>
    obtain ⟨ha,hb⟩ := of_decide_eq_true h
    exact gap_sound _ _ _ _ ha hb
  | pair p =>
    cases a <;> cases b <;> simp_all [crossChecks,Across,FaceTree.faces]
    exact plane_sound _ _ _ _ h
  | exactPair =>
    cases a <;> cases b <;> simp_all [crossChecks,Across,FaceTree.faces,proper_correct]
  | left x y ihx ihy =>
    cases a with
    | leaf => simp [crossChecks] at h
    | branch l r =>
      simp only [crossChecks,Bool.and_eq_true] at h
      intro f hf
      rcases List.mem_append.mp hf with hx | hy
      · exact ihx l b h.1 f hx
      · exact ihy r b h.2 f hy
  | right x y ihx ihy =>
    cases b with
    | leaf => simp [crossChecks] at h
    | branch l r =>
      simp only [crossChecks,Bool.and_eq_true] at h
      intro f hf g hg
      rcases List.mem_append.mp hg with hx | hy
      · exact ihx a l h.1 f hf g hx
      · exact ihy a r h.2 f hf g hy

private theorem internal_sound (m : Mesh) (e : InternalEvidence) (t : FaceTree)
    (h : internalChecks m e t = true) : t.faces.Pairwise (ProperContact m) := by
  induction e generalizing t with
  | leaf =>
    cases t <;> simp_all [internalChecks,FaceTree.faces]
  | branch a b cross iha ihb =>
    cases t with
    | leaf => simp [internalChecks] at h
    | branch l r =>
      simp only [internalChecks,Bool.and_eq_true] at h
      exact List.pairwise_append.mpr ⟨iha l h.1.1, ihb r h.1.2, cross_sound m cross l r h.2⟩

def acceptsTree (m : Mesh) (ds : List Dimension) (cycles : Array (List Nat))
    (keys : List EdgeKey) (t : FaceTree) (e : InternalEvidence) : Bool :=
  decide (0 < m.denominator) && indices m && nondegenerate m &&
    topologyFast m cycles keys && sameBag faceNumber t.faces m.faces && internalChecks m e t &&
    decide (∀ d ∈ ds, ExtentWithin m d)

theorem accepts_tree_sound (m : Mesh) (ds : List Dimension) (cycles : Array (List Nat))
    (keys : List EdgeKey) (t : FaceTree) (e : InternalEvidence) (h : acceptsTree m ds cycles keys t e = true) : Certified m ds := by
  simp only [acceptsTree, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd,hi⟩,hn⟩,ht⟩,hp⟩,he⟩,hs⟩ := h
  refine ⟨hd,(indices_correct m).mp hi,(nondegenerate_correct m).mp hn,topology_fast_sound m cycles keys ht,?_,hs⟩
  apply ((sameBag_perm _ _ _ hp).pairwise_iff _).mp (internal_sound m e t he)
  intro f g hfg u v hu hv huv
  exact (hfg v u hv hu (fun k => (huv k).symm)).symm

end ProofMesh.Proof
