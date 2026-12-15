import ProofMotion.Guides

/-! A ball drilled along its travel axis. All coordinates in this section
are cylindrical coordinates in the guide frame. The two plane stops bound
the axial motion. The central rail is a solid circular cylinder. -/
namespace ProofMotion
open V3

structure Sleeve where
  radius : Rat
  bore : Rat
  halfLength : Rat
  rail : Rat
  collar : Rat
  deriving Repr, DecidableEq

namespace Sleeve
def fits (b : Sleeve) : Bool :=
  decide (0 < b.rail ∧ b.rail < b.bore ∧ 0 < b.halfLength ∧
    b.bore < b.collar ∧ b.collar ≤ b.radius ∧
    b.bore*b.bore+b.halfLength*b.halfLength = b.radius*b.radius)

/-- Axial offset z and radial coordinate r belong to the slider. -/
def Material (b : Sleeve) (z r : ℝ) : Prop :=
  (b.bore:ℝ) ≤ r ∧ z^2+r^2 ≤ (b.radius:ℝ)^2

variable {b : Sleeve}

theorem dimensions (h : b.fits = true) :
    (0:ℝ) < b.rail ∧ (b.rail:ℝ) < b.bore ∧ (0:ℝ) < b.halfLength ∧
    (b.bore:ℝ) < b.collar ∧ (b.collar:ℝ) ≤ b.radius ∧
    (b.bore:ℝ)^2+(b.halfLength:ℝ)^2 = (b.radius:ℝ)^2 := by
  simp only [fits,decide_eq_true_eq] at h
  simp only [pow_two]
  exact_mod_cast h

/-- The complete material, including its boundary, is outside the rail
and axially contained between the two contact rims. -/
theorem bounds (h : b.fits = true) {z r : ℝ} (hm : b.Material z r) :
    (b.rail:ℝ) < r ∧ -(b.halfLength:ℝ) ≤ z ∧ z ≤ (b.halfLength:ℝ) := by
  obtain ⟨hr,hb,hz,_,_,he⟩ := dimensions h
  obtain ⟨hl,hs⟩ := hm
  have hsq := pow_le_pow_left₀ (hr.trans hb).le hl 2
  exact ⟨hb.trans_le hl,by nlinarith,by nlinarith⟩

theorem rims (h : b.fits = true) :
    b.Material (-(b.halfLength:ℝ)) b.bore ∧ b.Material b.halfLength b.bore ∧
    (b.bore:ℝ) < b.collar := by
  obtain ⟨_,_,_,hc,_,he⟩ := dimensions h
  exact ⟨⟨le_rfl,by linarith⟩,⟨le_rfl,by linarith⟩,hc⟩

end Sleeve

namespace Guide
noncomputable section
variable {a : Guide} {g : Q3}

def length (a : Guide) := Real.sqrt a.delta.real.sq

/-- True signed distance along the guide, measured from the start. -/
def axial (a : Guide) (g : Q3) (t : ℝ) :=
  ((a.position g t - a.start.real).dot a.delta.real)/a.length

theorem length_pos (ha : a.valid g = true) : 0 < a.length := by
  rw [length,← real_sq,Real.sqrt_pos]
  exact Rat.cast_pos.mpr (valid_iff.mp ha).1

theorem axial_exact (ha : a.valid g = true) (t : ℝ) :
    a.axial g t = min 1 (t^2/(a.event g:ℝ)) * a.length := by
  have hl := length_pos ha
  have h := event_pos_real ha
  have hs : a.delta.real.sq = a.length^2 :=
    (Real.sq_sqrt (V3.sq_nonneg a.delta.real)).symm
  rw [axial,position]
  rcases le_total (t^2) (a.event g:ℝ) with hp|hp
  · rw [min_eq_right ((div_le_one h).mpr hp),center_left ha hp,rate,real_scale]
    have he (v : R3) : a.start.real.along v (t^2)-a.start.real = scale (t^2) v := by
      ext <;> simp [along]
    rw [he,scale_dot,scale_dot,← V3.sq,hs]
    push_cast
    field_simp; ring
  · rw [min_eq_left ((one_le_div h).mpr hp),center_right hp,← real_sub]
    change a.delta.real.sq/a.length = 1*a.length
    rw [hs]; field_simp; ring

theorem axial_bounds (ha : a.valid g = true) (t : ℝ) :
    0 ≤ a.axial g t ∧ a.axial g t ≤ a.length := by
  have hl := length_pos ha
  rw [axial_exact ha]
  exact ⟨mul_nonneg (le_min zero_le_one (div_nonneg (_root_.sq_nonneg _) (event_pos_real ha).le))
    hl.le,mul_le_of_le_one_left hl.le (min_le_left _ _)⟩

theorem axial_stop (ha : a.valid g = true) {t : ℝ} (ht : 0 ≤ t) :
    a.axial g t = a.length ↔ a.arrival g ≤ t := by
  have hl := length_pos ha
  have he := event_pos_real ha
  rw [axial_exact ha,mul_eq_right₀ hl.ne',min_eq_left_iff,one_le_div he,
    Guide.arrival,Real.sqrt_le_iff,and_iff_right ht]

/-- Each point stays clear of the rail and between the two stop planes. -/
theorem assembly (ha : a.valid g = true) {b : Sleeve} (hf : b.fits = true)
    {z r : ℝ} (hm : b.Material z r) (t : ℝ) :
    (b.rail:ℝ) < r ∧ -(b.halfLength:ℝ) ≤ a.axial g t + z ∧
    a.axial g t + z ≤ a.length + b.halfLength := by
  obtain ⟨h,l,u⟩ := Sleeve.bounds hf hm
  obtain ⟨hp,hq⟩ := axial_bounds ha t
  exact ⟨h,by linarith,by linarith⟩

theorem collar_contact (ha : a.valid g = true) {b : Sleeve} (hf : b.fits = true)
    {t : ℝ} (ht : 0 ≤ t) :
    (∃ z r : ℝ, b.Material z r ∧ r ≤ b.collar ∧
      a.axial g t + z = a.length+b.halfLength) ↔ a.arrival g ≤ t := by
  rw [← axial_stop ha ht]
  constructor
  · rintro ⟨z,r,hm,_,he⟩
    have hu := (Sleeve.bounds hf hm).2.2
    have hl := (axial_bounds ha t).2
    linarith
  · intro he
    exact ⟨_,_,(Sleeve.rims hf).2.1,(Sleeve.rims hf).2.2.le,by rw [he]⟩

end
end Guide
end ProofMotion
