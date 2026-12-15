import ProofMotion.Geometry

namespace ProofMotion
open V3
noncomputable section

namespace Guide
variable {a b : Guide} {g : Q3}

def arrival (a : Guide) (g : Q3) : ℝ := Real.sqrt (a.event g)

/-- Real semantics of a caught slider. Its parameter u is elapsed time squared. -/
def center (a : Guide) (g : Q3) (u : ℝ) : R3 :=
  if (a.event g : ℝ) ≤ u then a.stop.real else a.start.real.along (a.rate g).real u

def position (a : Guide) (g : Q3) (t : ℝ) : R3 := a.center g (t^2)

theorem valid_iff : a.valid g = true ↔
    0 < a.delta.sq ∧ 0 < a.drive g ∧ 0 ≤ a.radius := decide_eq_true_iff

theorem event_pos (ha : a.valid g = true) : 0 < a.event g :=
  div_pos (mul_pos (by decide) (valid_iff.mp ha).1) (valid_iff.mp ha).2.1

theorem event_pos_real (ha : a.valid g = true) : (0:ℝ) < a.event g :=
  Rat.cast_pos.mpr (event_pos ha)

theorem arrival_pos (ha : a.valid g = true) : 0 < a.arrival g :=
  Real.sqrt_pos.2 (event_pos_real ha)

theorem arrival_sq (ha : a.valid g = true) : a.arrival g ^ 2 = (a.event g:ℝ) :=
  Real.sq_sqrt (event_pos_real ha).le

theorem arrival_le (_ha : a.valid g = true) (hb : b.valid g = true) :
    a.arrival g ≤ b.arrival g ↔ a.event g ≤ b.event g := by
  unfold arrival
  rw [Real.sqrt_le_sqrt_iff (event_pos_real hb).le,Rat.cast_le]

theorem arrival_eq (ha : a.valid g = true) (hb : b.valid g = true) :
    a.arrival g = b.arrival g ↔ a.event g = b.event g := by
  rw [le_antisymm_iff,arrival_le ha hb,arrival_le hb ha,le_antisymm_iff]

theorem at_event (ha : a.valid g = true) :
    a.start.along (a.rate g) (a.event g) = a.stop := by
  unfold rate along
  rw [scale_scale,mul_one_div_cancel (event_pos ha).ne']
  ext <;> simp [delta]

theorem center_right {s : ℝ} (hs : (a.event g : ℝ) ≤ s) :
    a.center g s = a.stop.real := if_pos hs

theorem center_left (ha : a.valid g = true) {s : ℝ} (hs : s ≤ a.event g) :
    a.center g s = a.start.real.along (a.rate g).real s := by
  rcases lt_or_eq_of_le hs with h|rfl
  · exact if_neg (not_le.mpr h)
  · rw [center_right le_rfl]
    simpa using congrArg V3.real (at_event ha).symm

@[simp] theorem sample_real (a : Guide) (g : Q3) (s : Rat) :
    (a.sample g s).real = a.center g s := by
  unfold sample center
  by_cases h : a.event g ≤ s
  · rw [if_pos h,if_pos (Rat.cast_le.mpr h)]
  · rw [if_neg h,if_neg (mt Rat.cast_le.mp h),real_along]

theorem sample_time (a : Guide) (g : Q3) {s : Rat} (hs : 0 ≤ s) :
    (a.sample g s).real = a.position g (Real.sqrt s) := by
  rw [sample_real,position,Real.sq_sqrt (Rat.cast_nonneg.mpr hs)]

theorem center_start (ha : a.valid g = true) : a.center g 0 = a.start.real := by
  rw [center_left ha (event_pos_real ha).le]
  ext <;> simp [along]

theorem center_before (ha : a.valid g = true) {s : ℝ} (hs : s ≤ a.event g) :
    a.center g s - a.stop.real =
      scale (1-s/(a.event g:ℝ)) (a.start.real-a.stop.real) := by
  rw [center_left ha hs,rate,real_scale]
  have h := (event_pos_real ha).ne'
  ext <;> simp [delta,along] <;> field_simp <;> ring

theorem reaches_iff (ha : a.valid g = true) (s : ℝ) :
    a.center g s = a.stop.real ↔ (a.event g:ℝ) ≤ s := by
  refine ⟨fun h => ?_,center_right⟩
  by_contra! hlt
  have he : (a.center g s).dist2 a.stop.real = 0 := (dist2_zero_iff _ _).mpr h
  rw [dist2,center_before ha hlt.le,sq_scale,← dist2,dist2_symm,dist2,
    ← real_sub,← real_sq] at he
  have hv : 0 < (a.delta.sq:ℝ) := Rat.cast_pos.mpr (valid_iff.mp ha).1
  have hp : 0 < 1-s/(a.event g:ℝ) :=
    sub_pos.mpr ((div_lt_one (event_pos_real ha)).mpr hlt)
  exact (mul_pos (pow_pos hp 2) hv).ne' he

theorem first_arrival (ha : a.valid g = true) {t : ℝ} (ht : 0 ≤ t) :
    a.position g t = a.stop.real ↔ a.arrival g ≤ t := by
  rw [position,reaches_iff ha,← arrival_sq ha]
  exact sq_le_sq₀ (arrival_pos ha).le ht

theorem interval (ha : a.valid g = true) {l h : Rat} (hl : 0 ≤ l)
    (hlo : l*l ≤ a.event g) (hhi : a.event g < h*h) (hh : 0 ≤ h) :
    (l:ℝ) ≤ a.arrival g ∧ a.arrival g < h := by
  constructor
  · rw [← sq_le_sq₀ (Rat.cast_nonneg.mpr hl) (arrival_pos ha).le,arrival_sq ha,pow_two]
    exact_mod_cast hlo
  · rw [← sq_lt_sq₀ (arrival_pos ha).le (Rat.cast_nonneg.mpr hh),arrival_sq ha,pow_two]
    exact_mod_cast hhi

end Guide
end
end ProofMotion
