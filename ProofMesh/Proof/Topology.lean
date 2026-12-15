import ProofMesh.Algorithm.Topology
import Mathlib.Tactic

namespace ProofMesh.Proof
open Algorithm Spec

theorem sameBag_perm {α : Type} [DecidableEq α] (code : α → Nat) (a b : List α)
    (h : sameBag code a b = true) : a.Perm b := by
  let le := fun (x y : α) => decide (code x ≤ code y)
  have he : a.mergeSort le = b.mergeSort le := of_decide_eq_true h
  exact (List.mergeSort_perm a le).symm.trans (he ▸ List.mergeSort_perm b le)

private theorem count_permuted {α : Type} [BEq α] {a b : List α} (h : a.Perm b) (k : α) :
    a.count k = b.count k := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.count_cons,ih]
  | swap x y xs =>
    simp only [List.count_cons]
    split <;> split <;> omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem count_once {α : Type} [BEq α] [LawfulBEq α] {l : List α} {k : α}
    (h : l.Nodup) (hm : k ∈ l) : l.count k = 1 := by
  induction l with
  | nil => simp at hm
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
    by_cases he : x=k
    · subst x
      simp [List.count_cons, List.count_eq_zero.mpr hx]
    · have hk := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
      simp [List.count_cons, he, ih ht hk]

private theorem double_count (l : List EdgeKey) (k : EdgeKey) :
    (doubleEdges l).count k = 2 * l.count k := by
  induction l with
  | nil => simp [doubleEdges]
  | cons e es ih =>
    simp only [doubleEdges,List.flatMap_cons,List.cons_append,List.nil_append,List.count_cons] at *
    split <;> omega

private def pick (v : Nat) (i : Incidence) : Option EdgeKey := if i.1 = v then some i.2 else none

private theorem pick_face (v : Nat) (f : Face) (wf : f.ids.Nodup) :
    (faceIncidences f).filterMap (pick v) = f.linkAt v := by
  rcases f with ⟨a,b,c⟩
  simp [Face.ids] at wf
  by_cases ha : v=a <;> by_cases hb : v=b <;> by_cases hc : v=c <;>
    simp_all [Face.linkAt,faceIncidences,pick,eq_comm]

private theorem pick_tag (v w : Nat) (es : List EdgeKey) :
    (es.map (fun e => (w,e))).filterMap (pick v) = if w=v then es else [] := by
  induction es with
  | nil => simp
  | cons e es ih => by_cases h : w=v <;> simp_all [pick]

private theorem pick_fans (v : Nat) (fan : Nat → List EdgeKey) (vs : List Nat) (h : vs.Nodup) :
    (fanIncidences vs fan).filterMap (pick v) = if v ∈ vs then fan v else [] := by
  induction vs with
  | nil => simp [fanIncidences]
  | cons w vs ih =>
    obtain ⟨hw,ht⟩ := List.nodup_cons.mp h
    simp only [fanIncidences,List.flatMap_cons,List.filterMap_append,pick_tag] at *
    by_cases he : w=v
    · subst w
      simp [hw,ih ht]
    · simp [he, Ne.symm he, ih ht]

private theorem mem_erase_loop (xs acc : List Nat) (v : Nat) :
    v ∈ List.eraseDups.loop xs acc ↔ v ∈ xs ∨ v ∈ acc := by
  induction xs generalizing acc with
  | nil => simp [List.eraseDups.loop]
  | cons a xs ih =>
    by_cases ha : a ∈ acc
    · have h : acc.elem a = true := by simpa using ha
      simp [List.eraseDups.loop,ha,ih]
      aesop
    · have h : acc.elem a = false := by simpa using ha
      simp [List.eraseDups.loop,ha,ih]
      tauto

private theorem nodup_erase_loop (xs acc : List Nat) (h : acc.Nodup) : (List.eraseDups.loop xs acc).Nodup := by
  induction xs generalizing acc with
  | nil => simpa [List.eraseDups.loop]
  | cons a xs ih =>
    by_cases ha : a ∈ acc
    · have hb : acc.elem a = true := by simpa using ha
      simpa [List.eraseDups.loop,ha] using ih acc h
    · have hb : acc.elem a = false := by simpa using ha
      simpa [List.eraseDups.loop,ha] using ih (a::acc) (List.nodup_cons.mpr ⟨ha,h⟩)

private theorem neighbor_perm {a b : List EdgeKey} (h : a.Perm b) : (neighbors a).Perm (neighbors b) := by
  unfold neighbors List.eraseDups
  apply (List.perm_ext_iff_of_nodup (nodup_erase_loop _ [] (by simp)) (nodup_erase_loop _ [] (by simp))).mpr
  intro v
  simpa only [mem_erase_loop,List.not_mem_nil,or_false] using
    (h.flatMap_right (fun e => [e.1,e.2])).mem_iff (a := v)

private theorem increasing_sound (xs : List Nat) (h : increasing xs = true) : xs.Chain' (· < ·) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact .nil
    | cons y ys =>
      simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons h.1 (ih h.2)

theorem topology_fast_sound (m : Mesh) (cycles : Array (List Nat)) (keys : List EdgeKey)
    (h : topologyFast m cycles keys = true) : ClosedManifold m := by
  simp only [topologyFast,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hne,hface⟩,hsort⟩,he⟩,hi⟩,hc⟩ := h
  have hp := sameBag_perm _ _ _ he
  have hrecords := sameBag_perm _ _ _ hi
  refine ⟨hne,hface,?_,?_⟩
  · intro e hem
    have ink : e ∈ keys := by simpa [doubleEdges] using hp.mem_iff.mp hem
    have nd : keys.Nodup := by
      apply List.Nodup.of_map edgeNumber
      exact (List.chain'_iff_pairwise.mp (increasing_sound _ hsort)).imp (fun h => ne_of_lt h)
    rw [count_permuted hp e, double_count, count_once nd ink]
  · intro v hv
    let order := cycles[v]?.getD []
    let fan := fun (w : Nat) => cycleEdges (cycles[w]?.getD [])
    have hpick := hrecords.filterMap (pick v)
    have hl : (m.faces.flatMap faceIncidences).filterMap (pick v) = link m v := by
      rw [List.filterMap_flatMap]
      exact List.flatMap_congr fun f hf => pick_face v f (hface f hf)
    have hr := pick_fans v fan _ (List.nodup_range m.vertices.size)
    rw [if_pos hv] at hr
    have hlink : (link m v).Perm (fan v) := by rwa [hl,hr] at hpick
    obtain ⟨hn,hs,hcy⟩ := hc v hv
    exact ⟨order,List.mem_permutations.mpr (hn.trans (neighbor_perm hlink).symm),hs,hcy.trans hlink.symm⟩

end ProofMesh.Proof
