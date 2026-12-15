import ProofMotion.Frame
import ProofMotion.Algebra

/-! Exact crossing coordinates, including edge hits, reversed winding,
and a zero determinant branch. The specification quantifies over *real*
ray times and barycentric weights. -/
namespace ProofMotion.Triangle
open V3

private theorem cramer (a b v w : Q3) (h : (a.cross b).dot v ≠ 0) :
    w.along v (-((a.cross b).dot w) / (a.cross b).dot v) =
    scale ((w.cross b).dot v / (a.cross b).dot v) a +
    scale ((a.cross w).dot v / (a.cross b).dot v) b := by
  ext <;> simp only [along,add_x,add_y,add_z,scale_x,scale_y,scale_z] <;>
    field_simp <;> simp only [cross,dot] <;> ring

private theorem recover (a b v : R3) (u s t : ℝ) :
    let w := scale u a + scale s b - scale t v;
    -((a.cross b).dot w) = t * (a.cross b).dot v ∧
    (w.cross b).dot v = u * (a.cross b).dot v ∧
    (a.cross w).dot v = s * (a.cross b).dot v := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> simp [cross,dot] <;> ring

/-- Point on the infinite ray line equals a point on the triangle plane. -/
def Incidence (f : Triangle) (r : Ray) (t u v : ℝ) : Prop :=
  (r.origin.real - f.a.real).along r.vector.real t =
    scale u f.edge1.real + scale v f.edge2.real

def Hits (f : Triangle) (r : Ray) : Prop :=
  ∃ t u v : ℝ, 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ f.Incidence r t u v

variable {f : Triangle} {r : Ray}

theorem crossing_exact (h : f.det r ≠ 0) :
    f.Incidence r (f.crossing r).time (f.crossing r).u (f.crossing r).v := by
  have aux := cramer f.edge1 f.edge2 r.vector (r.origin-f.a) h
  simpa only [Incidence,crossing,det,normal,real_along,real_add,real_sub,real_scale]
    using congrArg V3.real aux

theorem crossing_unique (h : f.det r ≠ 0) {t u v : ℝ} (hc : f.Incidence r t u v) :
    ((f.crossing r).time:ℝ) = t ∧ ((f.crossing r).u:ℝ) = u ∧ ((f.crossing r).v:ℝ) = v := by
  have w : (r.origin-f.a).real = scale u f.edge1.real+scale v f.edge2.real - scale t r.vector.real := by
    rw [real_sub,← hc]
    ext <;> simp [along]
  have hn : (f.det r:ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h
  simp only [crossing,Rat.cast_div,Rat.cast_neg,div_eq_iff hn,real_dot,w,real_cross]
  simp only [det,normal,real_dot,real_cross]
  exact recover _ _ _ _ _ _

theorem rayHit_iff (h : f.det r ≠ 0) :
    f.rayHit r = some true ↔ f.Hits r := by
  simp only [rayHit,if_neg h,Option.some.injEq,decide_eq_true_eq]
  constructor
  · rintro ⟨ht,hu,hv,hd⟩
    refine ⟨_,_,_,?_,?_,?_,?_,crossing_exact h⟩ <;> exact_mod_cast (by assumption)
  · rintro ⟨t,u,v,ht,hu,hv,hd,hc⟩
    obtain ⟨rfl,rfl,rfl⟩ := crossing_unique h hc
    exact ⟨by exact_mod_cast ht,by exact_mod_cast hu,by exact_mod_cast hv,by exact_mod_cast hd⟩

theorem rayHit_parallel (f : Triangle) (r : Ray) :
    f.rayHit r = none ↔ f.det r = 0 := by
  by_cases h : f.det r = 0 <;> simp [rayHit,h]
end ProofMotion.Triangle
