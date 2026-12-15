import ProofMesh.Spec.Contact
import ProofMesh.Algorithm.Plane
import Mathlib.Tactic

namespace ProofMesh.Proof
open Spec Algorithm

private def value (m : Mesh) (p : Plane) (f : Face) (w : Weights) : ℝ :=
  mix w (p.atPoint (m.point f.a)) (p.atPoint (m.point f.b)) (p.atPoint (m.point f.c))

private theorem value_eq (m : Mesh) (p : Plane) (f : Face) (w : Weights) (h : w.InSimplex) :
    value m p f w = (p.nx : ℝ) * location m f w .x + (p.ny : ℝ) * location m f w .y +
      (p.nz : ℝ) * location m f w .z + p.offset := by
  simp only [value, mix, Plane.atPoint, location, V3.coord, Int.cast_add, Int.cast_mul]
  linear_combination (p.offset : ℝ) * h.2.2.2

private theorem side_nonnegative (m : Mesh) (p : Plane) (f g : Face) (w : Weights)
    (h : Side m p f g) (hw : w.InSimplex) : 0 ≤ value m p f w := by
  have ha := (h f.a (by simp [Face.ids])).1
  have hb := (h f.b (by simp [Face.ids])).1
  have hc := (h f.c (by simp [Face.ids])).1
  exact add_nonneg (add_nonneg (mul_nonneg hw.1 (by exact_mod_cast ha))
    (mul_nonneg hw.2.1 (by exact_mod_cast hb))) (mul_nonneg hw.2.2.1 (by exact_mod_cast hc))

private theorem zero_supported (m : Mesh) (p : Plane) (f g : Face) (w : Weights)
    (h : Side m p f g) (hw : w.InSimplex) (hz : value m p f w = 0) :
    SupportedOn f g w := by
  have ha := h f.a (by simp [Face.ids])
  have hb := h f.b (by simp [Face.ids])
  have hc := h f.c (by simp [Face.ids])
  have na : 0 ≤ w.a * (p.atPoint (m.point f.a) : ℝ) := mul_nonneg hw.1 (by exact_mod_cast ha.1)
  have nb : 0 ≤ w.b * (p.atPoint (m.point f.b) : ℝ) := mul_nonneg hw.2.1 (by exact_mod_cast hb.1)
  have nc : 0 ≤ w.c * (p.atPoint (m.point f.c) : ℝ) := mul_nonneg hw.2.2.1 (by exact_mod_cast hc.1)
  unfold value mix at hz
  refine ⟨fun hn => ?_, fun hn => ?_, fun hn => ?_⟩
  · have hp : 0 < (p.atPoint (m.point f.a) : ℝ) := by exact_mod_cast ha.2 hn
    exact (mul_eq_zero.mp (show w.a * (p.atPoint (m.point f.a) : ℝ) = 0 by linarith)).resolve_right hp.ne'
  · have hp : 0 < (p.atPoint (m.point f.b) : ℝ) := by exact_mod_cast hb.2 hn
    exact (mul_eq_zero.mp (show w.b * (p.atPoint (m.point f.b) : ℝ) = 0 by linarith)).resolve_right hp.ne'
  · have hp : 0 < (p.atPoint (m.point f.c) : ℝ) := by exact_mod_cast hc.2 hn
    exact (mul_eq_zero.mp (show w.c * (p.atPoint (m.point f.c) : ℝ) = 0 by linarith)).resolve_right hp.ne'

theorem plane_sound (m : Mesh) (p : Plane) (f g : Face) (h : planeChecks m p f g = true) :
    ProperContact m f g := by
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  intro u v hu hv pos
  have h₁ := side_nonnegative m p f g u ha hu
  have h₂ := side_nonnegative m p.flip g f v hb hv
  have heq : value m p f u + value m p.flip g v = 0 := by
    rw [value_eq _ _ _ _ hu, value_eq _ _ _ _ hv, pos .x, pos .y, pos .z]
    simp only [Plane.flip, Int.cast_neg]
    ring
  exact ⟨zero_supported _ _ _ _ _ ha hu (by linarith), zero_supported _ _ _ _ _ hb hv (by linarith)⟩

end ProofMesh.Proof

namespace ProofMesh.Proof
open Spec Algorithm

private theorem row_sound (m : Mesh) (f : Face) (fs : List Face) (ps : List Plane)
    (h : rowChecks m f fs ps = true) : ∀ g ∈ fs, ProperContact m f g := by
  induction fs generalizing ps with
  | nil => simp
  | cons g gs ih =>
    cases ps with
    | nil => simp [rowChecks] at h
    | cons p ps =>
      simp only [rowChecks, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨plane_sound _ _ _ _ h.1, ih _ h.2⟩

theorem table_sound (m : Mesh) (fs : List Face) (rows : List (List Plane))
    (h : tableChecks m fs rows = true) : fs.Pairwise (ProperContact m) := by
  induction fs generalizing rows with
  | nil => exact .nil
  | cons f fs ih =>
    cases rows with
    | nil => simp [tableChecks] at h
    | cons row rows =>
      simp only [tableChecks, Bool.and_eq_true] at h
      exact .cons (row_sound m f fs row h.1) (ih _ h.2)

end ProofMesh.Proof
