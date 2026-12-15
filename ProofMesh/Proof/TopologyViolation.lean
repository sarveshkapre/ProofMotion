import ProofMesh.Proof.Inspection

namespace ProofMesh.Proof
open Spec

/-- A disconnected vertex link has an edge cut with both colors present and
no edge between the colors. Checking this witness needs no cycle search. -/
inductive TopologyViolation
  | emptySurface
  | edgeCount (a b : Nat)
  | shortLink (v : Nat)
  | disconnected (v a b : Nat) (component : List Nat)

def TopologyViolation.checks (m : Mesh) : TopologyViolation → Bool
  | .emptySurface => m.faces.isEmpty
  | .edgeCount a b =>
      let es := m.faces.flatMap Face.edges
      decide (edge a b ∈ es ∧ es.count (edge a b) ≠ 2)
  | .shortLink v => decide (v < m.vertices.size ∧ (neighbors (link m v)).length < 3)
  | .disconnected v a b component =>
      let es := link m v
      let ns := neighbors es
      decide (v < m.vertices.size ∧ a ∈ ns ∧ b ∈ ns ∧
        component.contains a ≠ component.contains b ∧
        ∀ e ∈ es, component.contains e.1 = component.contains e.2)

private theorem edge_color (c : Nat → Bool) (x y : Nat)
    (h : c (edge x y).1 = c (edge x y).2) : c x = c y := by
  rcases le_total x y with hxy | hyx
  · simpa [edge,min_eq_left hxy,max_eq_right hxy] using h
  · simpa [edge,min_eq_right hyx,max_eq_left hyx] using h.symm

private theorem walk_color (c : Nat → Bool) (x last : Nat) (xs : List Nat)
    (h : ∀ e ∈ (x::xs).zipWith edge (xs ++ [last]), c e.1 = c e.2) :
    ∀ z ∈ x::xs, c z = c x := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hxy := edge_color c x y (h _ (List.mem_cons_self ..))
    have ht : ∀ e ∈ (y::ys).zipWith edge (ys ++ [last]), c e.1 = c e.2 :=
      fun e he => h e (List.mem_cons_of_mem _ he)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · rfl
    · exact (ih y ht z hm).trans hxy.symm

theorem topology_violation_sound (m : Mesh) (w : TopologyViolation)
    (h : w.checks m = true) : ¬ClosedManifold m := by
  intro closed
  cases w with
  | emptySurface => exact closed.1 (List.isEmpty_iff.mp h)
  | edgeCount a b =>
    obtain ⟨hm,hc⟩ := of_decide_eq_true h
    exact hc (closed.2.2.1 _ hm)
  | shortLink v =>
    obtain ⟨hv,hs⟩ := of_decide_eq_true h
    obtain ⟨order,hp,hl,_⟩ := closed.2.2.2 v (List.mem_range.mpr hv)
    have het := (List.mem_permutations.mp hp).length_eq
    omega
  | disconnected v a b component =>
    obtain ⟨hv,ha,hb,hd,hc⟩ := of_decide_eq_true h
    obtain ⟨order,hp,_,he⟩ := closed.2.2.2 v (List.mem_range.mpr hv)
    have perm := List.mem_permutations.mp hp
    have h₁ := perm.mem_iff.mpr ha
    have h₂ := perm.mem_iff.mpr hb
    cases order with
    | nil => simp at h₁
    | cons x xs =>
      have hw : ∀ e ∈ cycleEdges (x::xs), component.contains e.1 = component.contains e.2 :=
        fun e hm => hc e (he.mem_iff.mp hm)
      have single := walk_color component.contains x x xs hw
      exact hd ((single a h₁).trans (single b h₂).symm)

end ProofMesh.Proof
