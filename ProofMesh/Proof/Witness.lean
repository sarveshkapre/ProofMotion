import ProofMesh.Proof.Inspection
import ProofMesh.Algorithm.Witness
namespace ProofMesh.Proof
open Algorithm Spec

private noncomputable def normalized (w : V3) : Weights :=
  ⟨w.x / (mass w : ℝ), w.y / (mass w : ℝ), w.z / (mass w : ℝ)⟩

private theorem normalized_simplex (w : V3) (h : ValidMass w) : (normalized w).InSimplex := by
  have hp : 0 < (mass w : ℝ) := by exact_mod_cast h.2.2.2
  refine ⟨div_nonneg (by exact_mod_cast h.1) hp.le,
    div_nonneg (by exact_mod_cast h.2.1) hp.le, div_nonneg (by exact_mod_cast h.2.2.1) hp.le, ?_⟩
  simp only [normalized, ← add_div]
  apply (div_eq_iff hp.ne').mpr
  simp [mass]

private theorem normalized_location (m : Mesh) (f : Face) (w : V3) (k : Axis) :
    location m f (normalized w) k = (moment m f w k : ℝ) / mass w := by
  simp only [location, normalized, mix, moment, Int.cast_add, Int.cast_mul]
  ring

private theorem outside_unsupported (f g : Face) (w : V3) (h : ValidMass w)
    (hx : PositiveOutside f g w) : ¬SupportedOn f g (normalized w) := by
  intro hs
  have hp : 0 < (mass w : ℝ) := by exact_mod_cast h.2.2.2
  rcases hx with ⟨ha,hw⟩ | ⟨hb,hw⟩ | ⟨hc,hw⟩
  · exact (div_pos (show 0 < (w.x : ℝ) by exact_mod_cast hw) hp).ne' (hs.1 ha)
  · exact (div_pos (show 0 < (w.y : ℝ) by exact_mod_cast hw) hp).ne' (hs.2.1 hb)
  · exact (div_pos (show 0 < (w.z : ℝ) by exact_mod_cast hw) hp).ne' (hs.2.2 hc)

theorem crossing_improper (m : Mesh) (f g : Face) (u v : V3) (h : CrossingWitness m f g u v) :
    ¬ProperContact m f g := by
  obtain ⟨hu,hv,hm,hx,hy,hz,ho⟩ := h
  intro hc
  have ⟨hl,hr⟩ := hc _ _ (normalized_simplex _ hu) (normalized_simplex _ hv) (by
    intro k
    rw [normalized_location, normalized_location, hm]
    cases k <;> simp only [hx,hy,hz])
  rcases ho with h | h
  · exact outside_unsupported _ _ _ hu h hl
  · exact outside_unsupported _ _ _ hv h hr

theorem rejected_crossing (m : Mesh) (ds : List Dimension) (i j : Fin m.faces.length)
    (hij : i < j) (u v : V3) (h : CrossingWitness m (m.faces.get i) (m.faces.get j) u v) :
    ¬Certified m ds := fun cert =>
  crossing_improper _ _ _ _ _ h ((List.pairwise_iff_get.mp cert.embedded) i j hij)

end ProofMesh.Proof
