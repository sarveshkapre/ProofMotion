import ProofMotion.Algebra

/-! Continuous geometry from rational endpoints. All minima include both
ends of the closed interval. Equality of distances counts as contact. -/
namespace ProofMotion
open V3

theorem project_orthogonal (p n : Q3) (hn : 0 < n.sq) :
    (p-project p n).dot n = 0 := by
  rw [dot_symm, dot_sub, project, dot_scale, dot_symm n p]
  change p.dot n - p.dot n / n.sq * n.sq = 0
  rw [div_mul_cancel₀ _ hn.ne',sub_self]

theorem mirror_preserves (p n : Q3) (hn : 0 < n.sq) :
    (mirror p n).sq = p.sq ∧ (mirror p n).dot n = -(p.dot n) := by
  constructor
  · rw [mirror,sq_sub,dot_scale,sq_scale,project,dot_scale,sq_scale]
    field_simp
    ring
  · rw [dot_symm,mirror,dot_sub,dot_scale,project,dot_scale,dot_symm n p]
    change p.dot n - 2 * (p.dot n / n.sq * n.sq) = -(p.dot n)
    rw [div_mul_cancel₀ _ hn.ne']
    ring

def Minimizes (p v : R3) (lo hi u : ℝ) : Prop :=
  lo ≤ u ∧ u ≤ hi ∧ ∀ s, lo ≤ s → s ≤ hi → (p.along v u).sq ≤ (p.along v s).sq

private theorem compare_at (p v : R3) (u t : ℝ)
    (h : 0 ≤ (t-u)*(p.dot v+u*v.sq)) :
    (p.along v u).sq ≤ (p.along v t).sq := by
  rw [sq_along,sq_along]
  have hsq := mul_nonneg (_root_.sq_nonneg (t-u)) (V3.sq_nonneg v)
  linear_combination hsq + 2 * h

private theorem minimum_interior {p v : R3} {a b u : ℝ} (ha : a ≤ u)
    (hb : u ≤ b) (hz : p.dot v+u*v.sq = 0) : Minimizes p v a b u :=
  ⟨ha,hb,fun s _ _ => compare_at p v u s (by rw [hz,mul_zero])⟩

private theorem minimum_left {p v : R3} {a b : ℝ} (hab : a ≤ b)
    (hm : 0 ≤ p.dot v + a*v.sq) : Minimizes p v a b a :=
  ⟨le_rfl,hab,fun s hs _ => compare_at p v a s (mul_nonneg (sub_nonneg.mpr hs) hm)⟩

private theorem minimum_right {p v : R3} {a b : ℝ} (hab : a ≤ b)
    (hm : p.dot v + b*v.sq ≤ 0) : Minimizes p v a b b :=
  ⟨hab,le_rfl,fun s _ hs => compare_at p v b s (mul_nonneg_of_nonpos_of_nonpos
    (sub_nonpos.mpr hs) hm)⟩

/-- The rational key selected by the actual executable minimizes over
*every real parameter*, including cases where the line is a point. -/
theorem closest_correct (p v : Q3) {a b : Rat} (hab : a ≤ b) :
    Minimizes p.real v.real a b (closest p v a b) := by
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  unfold closest
  split
  next hv =>
    dsimp only
    split
    next ha =>
      apply minimum_left hab'
      have h : 0 ≤ p.dot v + a*v.sq := by linarith [(div_le_iff₀ hv).mp ha]
      simpa using (Rat.cast_nonneg (K:=ℝ)).mpr h
    next ha =>
      split
      next hb =>
        apply minimum_right hab'
        have h : p.dot v + b*v.sq ≤ 0 := by linarith [(le_div_iff₀ hv).mp hb]
        simpa using (Rat.cast_nonpos (K:=ℝ)).mpr h
      next hb =>
        apply minimum_interior (Rat.cast_le.mpr (le_of_not_ge ha))
          (Rat.cast_le.mpr (le_of_not_ge hb))
        have hz : p.dot v + -(p.dot v) / v.sq * v.sq = 0 := by
          rw [div_mul_cancel₀ _ hv.ne',add_neg_cancel]
        simpa using congrArg (fun x : Rat => (x : ℝ)) hz
  next hv =>
    have hz := (V3.sq_zero_iff _).mp (le_antisymm (le_of_not_gt hv) (V3.sq_nonneg v))
    subst v
    apply minimum_left hab'
    simp [V3.sq,dot]

theorem foot_correct (a b x : Q3) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
    (segmentFoot a b x).real = a.real.along (b.real-a.real) u ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (segmentFoot a b x).real.dist2 x.real ≤
        (a.real.along (b.real-a.real) t).dist2 x.real := by
  obtain ⟨hl,hr,hs⟩ := closest_correct (a-x) (b-a) (show (0:Rat) ≤ 1 from by decide)
  refine ⟨(closest (a-x) (b-a) 0 1 : ℝ), by simpa using hl, by simpa using hr, ?_, ?_⟩
  · simp [segmentFoot]
  · intro t ht ht'
    have h := hs t (by simpa using ht) (by simpa using ht')
    have rel (v : R3) (s : ℝ) : a.real.along v s - x.real = (a.real-x.real).along v s := by
      ext <;> simp [along] <;> ring
    simpa only [segmentFoot,dist2,real_along,real_sub,rel] using h

theorem sphereClear_correct (a b : Q3) (ra rb : Rat) :
    sphereClear a b ra rb = true ↔ ((ra:ℝ)+rb)^2 < a.real.dist2 b.real := by
  rw [sphereClear,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ)]
  simp [pow_two]
end ProofMotion
