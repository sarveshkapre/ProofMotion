import ProofMotion.Clock

/-!
The inverse problem. For any nonzero uniform acceleration g and fixed
arrival time squared e, the admissible starting displacements (relative
to their stops) lie on a sphere centered at -e g / 4, through the origin.
The sphere of the moving centers evolves by replacing e with e - t².
In a plane containing g this is Galileo's circle. Each lane can have its
own translated endpoint. The theorem is bidirectional.
-/
namespace ProofMotion
open V3
noncomputable section

def IsoSphere (g : R3) (e : ℝ) (d : R3) : Prop :=
  (d + scale (e/4) g).sq = (scale (e/4) g).sq

theorem sphere_iff_dot (g : R3) (e : ℝ) (d : R3) :
    IsoSphere g e d ↔ 2*d.sq = e * g.dot (-d) := by
  have h : g.dot (-d) = -d.dot g := by simp [dot]; ring
  rw [IsoSphere,sq_add,dot_scale,h]
  constructor <;> intro hh <;> linarith

theorem scaled_sphere (g d : R3) (e r : ℝ) (hr : r ≠ 0) :
    IsoSphere g e (scale r d) ↔ IsoSphere g (e/r) d := by
  have h : -(scale r d) = scale r (-d) := by ext <;> simp
  rw [sphere_iff_dot,sphere_iff_dot,sq_scale,h,dot_scale]
  constructor
  · intro he
    field_simp
    apply mul_left_cancel₀ hr
    linear_combination he
  · intro he
    field_simp at he
    linear_combination r * he

namespace Guide
variable {a : Guide} {g : Q3}

theorem start_on_sphere (ha : a.valid g = true) (e : ℝ) :
    IsoSphere g.real e (a.start.real-a.stop.real) ↔ (a.event g:ℝ) = e := by
  have he : -(a.start.real-a.stop.real) = a.delta.real := by
    ext <;> simp [delta]
  have hp := Rat.cast_pos (K:=ℝ) |>.mpr (valid_iff.mp ha).2.1
  rw [sphere_iff_dot,he,← dist2,dist2_symm,dist2,← real_sub]
  change 2*a.delta.real.sq = e * g.real.dot a.delta.real ↔ _
  rw [← real_dot,← real_sq,event,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,div_eq_iff hp.ne']
  rfl

/-- Up to first arrival the center lies on a *unique* member of the
one-parameter family of tangent spheres. At the stop all spheres meet,
which is why the strict inequality in this equivalence matters. -/
theorem moving_sphere_iff (ha : a.valid g = true) {s : ℝ}
    (hs : s < a.event g) (e : ℝ) :
    IsoSphere g.real e (a.center g s-a.stop.real) ↔ (a.event g:ℝ)-s = e := by
  have hp := event_pos_real ha
  have hr := sub_pos.mpr ((div_lt_one hp).mpr hs)
  rw [center_before ha hs.le,scaled_sphere _ _ _ _ hr.ne',start_on_sphere ha,eq_div_iff hr.ne']
  have he : (a.event g:ℝ)*(1-s/a.event g) = a.event g-s := by field_simp
  rw [he]

theorem contracting (ha : a.valid g = true) {s : ℝ} (hs : s ≤ a.event g) :
    IsoSphere g.real (a.event g-s) (a.center g s-a.stop.real) := by
  rcases lt_or_eq_of_le hs with h|rfl
  · exact (moving_sphere_iff ha h _).mpr rfl
  · rw [center_right le_rfl]
    simp [IsoSphere,V3.sq,dot]

end Guide

theorem common_sphere_iff {w : System} (h : w.Valid) {e : Rat} (he : 0 ≤ e) :
    (∀ a ∈ w.guides, IsoSphere w.field.real e (a.start.real-a.stop.real)) ↔
    ∀ a ∈ w.guides, a.arrival w.field = Real.sqrt e := by
  rw [← System.allAt_iff h he]
  simp only [System.allAt,List.all_eq_true,decide_eq_true_eq]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [Guide.start_on_sphere (h.2 a ha),Rat.cast_inj]

/-- In the front projection x is horizontal, z up and y is lane depth. -/
def InRing (d : R3) (r : ℝ) : Prop := d.x^2 + (d.z-r)^2 = r^2

def down (g : Rat) : Q3 := ⟨0,0,-g⟩
def ringRadius (g : Rat) (e s : ℝ) := (g:ℝ)*(e-s)/4

theorem sphere_in_profile (g : Rat) (e : ℝ) (d : R3) (hy : d.y = 0) :
    IsoSphere (down g).real e d ↔ InRing d ((g:ℝ)*e/4) := by
  rw [IsoSphere,InRing]
  simp only [V3.sq,dot,add_x,add_y,add_z,scale_x,scale_y,scale_z,down,
    real_x,real_y,real_z,hy,Rat.cast_zero,Rat.cast_neg]
  constructor <;> intro hh <;> linarith

theorem Guide.depth_constant {a : Guide} {g : Q3}
    (hy : a.start.y = a.stop.y) (s : ℝ) :
    (a.center g s-a.stop.real).y = 0 := by
  unfold Guide.center
  split <;> simp [along,Guide.rate,Guide.delta,hy]

theorem Guide.on_circle {a : Guide} {g : Rat} (h : a.valid (down g) = true)
    (hy : a.start.y = a.stop.y) {s : ℝ} (hs : s ≤ a.event (down g)) :
    InRing (a.center (down g) s - a.stop.real)
      (ringRadius g (a.event (down g)) s) :=
  (sphere_in_profile _ _ _ (Guide.depth_constant hy s)).mp (Guide.contracting h hs)

theorem Guide.on_circle_iff {a : Guide} {g : Rat}
    (h : a.valid (down g) = true) (hy : a.start.y = a.stop.y)
    {s : ℝ} (hs : s < a.event (down g)) (e : ℝ) :
    InRing (a.center (down g) s - a.stop.real) (ringRadius g e s) ↔
      (a.event (down g):ℝ) = e := by
  rw [ringRadius,← sphere_in_profile g _ _ (Guide.depth_constant hy s),
    Guide.moving_sphere_iff h hs,sub_left_inj]

theorem radius_gap (g : Rat) (e₁ e₂ s : ℝ) :
    ringRadius g e₁ s - ringRadius g e₂ s = (g:ℝ)*(e₁-e₂)/4 := by
  unfold ringRadius
  ring

end
end ProofMotion
