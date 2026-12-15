import ProofMotion.Dynamics

/-! Inverse authoring for a fixed arrival time in a uniform field. -/
namespace ProofMotion.Flow
noncomputable section

/-- With the release point fixed, exactly one velocity hits the target. -/
def aim (p q a : R3) (T : ℝ) : R3 :=
  (V3.scale (1/T) (q-p)).along a (-(T/2))

theorem aim_coord (p q a : R3) {T : ℝ} (k : Axis) :
    (aim p q a T).coord k =
      (q.coord k - p.coord k) / T - T / 2 * a.coord k := by
  cases k <;> simp [aim, V3.along, V3.coord, V3.scale] <;> ring

theorem aim_iff (p q a v : R3) {T : ℝ} (h : 0 < T) :
    (Flow.mk p v a).path T = q ↔ v = aim p q a T := by
  constructor
  · intro he
    apply V3.coord_ext
    intro k
    have hk := congrArg (fun r : R3 => r.coord k) he
    dsimp only at hk
    rw [path_coord] at hk
    rw [aim_coord p q a]
    field_simp
    linear_combination 2 * hk
  · rintro rfl
    apply V3.coord_ext
    intro k
    rw [path_coord]
    dsimp only
    rw [aim_coord p q a]
    field_simp
    ring

/-- For a locked velocity the release point is uniquely determined. -/
def release (q v a : R3) (T : ℝ) : R3 :=
  (q.along v (-T)).along a (-(T*T/2))

theorem release_iff (p q a v : R3) (T : ℝ) :
    (Flow.mk p v a).path T = q ↔ p = release q v a T := by
  constructor
  · intro he
    apply V3.coord_ext
    intro k
    have hk := congrArg (fun r : R3 => r.coord k) he
    dsimp only at hk
    rw [path_coord] at hk
    cases k <;> simp [release, V3.along, V3.coord] at * <;> linarith
  · rintro rfl
    apply V3.coord_ext
    intro k
    rw [path_coord]
    cases k <;> simp [release, V3.along, V3.coord] <;> ring

/-- A launch from above the catch plane reaches it for the first time
    at the specified arrival, even if the initial velocity is upward. -/
theorem first_arrival (f : Flow) (ha : f.a.coord .z ≤ 0)
    {s T : ℝ} (height : (f.path T).coord .z < f.p.coord .z)
    (hs : 0 ≤ s) (ht : s < T) :
    (f.path T).coord .z < (f.path s).coord .z := by
  have hp : 0 < T := lt_of_le_of_lt hs ht
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr height)
  have h' := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg hs hp.le) (sub_pos.mpr ht).le) ha
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [path_coord, path_coord]
  rw [path_coord] at h
  linarith

end
end ProofMotion.Flow
