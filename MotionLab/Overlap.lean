import ProofMotion.CubicProof

/-!
Continuous test for a uniform-clock cubic track against a piecewise linear
reference, with different event times. The intersections can be tiny. No
endpoints are snapped and no neighbourhood of an impact is skipped.
-/
namespace MotionLab
open ProofMotion

namespace Affine
def close (a b : AxisLaw) (e u : Rat) : Prop :=
  -e ≤ a.atTime u - b.atTime u ∧ a.atTime u - b.atTime u ≤ e
instance (a b : AxisLaw) (e u : Rat) : Decidable (close a b e u) := by
  unfold close
  infer_instance

theorem between {a b : AxisLaw} {e lo hi : Rat}
    (ha : a.accel = 0) (hb : b.accel = 0)
    (l : close a b e lo) (r : close a b e hi) (u : ℝ)
    (hu : (lo:ℝ) ≤ u) (hv : u ≤ hi) :
    |a.position u - b.position u| ≤ (e:ℝ) := by
  have atBound (w : Rat) (h : close a b e w) :
      -(e:ℝ) ≤ a.position w - b.position w ∧ a.position w - b.position w ≤ (e:ℝ) := by
    have m : -(e:ℝ) ≤ (a.atTime w:ℝ) - b.atTime w ∧
        (a.atTime w:ℝ) - b.atTime w ≤ (e:ℝ) := by
      unfold close at h
      exact_mod_cast h
    simpa [AxisLaw.position,AxisLaw.atTime,ha,hb] using m
  have x := atBound lo l
  have y := atBound hi r
  rw [abs_le]
  simp only [AxisLaw.position,ha,hb,Rat.cast_zero,mul_zero,zero_div,add_zero] at x y ⊢
  rcases le_total (a.vel:ℝ) b.vel with h | h
  · have t := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    have s := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)
    constructor <;> linarith
  · have t := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)
    have s := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv)
    constructor <;> linarith

/-- Axis origin shifted by d. -/
def offset (s : AxisLaw) (d : Rat) : AxisLaw := ⟨s.pos+d*s.vel,s.vel,0⟩

theorem position (s : AxisLaw) (h : s.accel = 0) (x y : Rat) (t : ℝ) :
    (offset s (x-y)).position (t-x) = s.position (t-y) := by
  simp [offset,AxisLaw.position,h]
  ring
end Affine

structure Span where
  start : Rat
  stop : Rat
  curve : Cubic
  deriving DecidableEq,Repr

namespace Span

def dt (p : Span) := p.stop - p.start
def legal (p : Span) : Bool :=
  decide (0 < p.dt ∧ p.curve.a.time = 0 ∧ p.curve.b.time = p.dt/3 ∧
          p.curve.c.time = 2*p.dt/3 ∧ p.curve.d.time = p.dt)

def chord (p : Span) : AxisLaw :=
  ⟨p.curve.a.pos,(p.curve.d.pos-p.curve.a.pos)/p.dt,0⟩

noncomputable def sample (p : Span) (t : ℝ) :=
  p.curve.value ((t - p.start)/(p.dt:ℝ))

theorem local_bound {p : Span} (hp : p.legal = true)
    {t : ℝ} (lo : (p.start:ℝ) ≤ t) (hi : t ≤ p.stop) :
    |p.sample t - p.chord.position (t-p.start)| ≤ (p.curve.bound p.chord:ℝ) := by
  simp only [legal,decide_eq_true_eq] at hp
  obtain ⟨hd,ha,hb,hc,he⟩ := hp
  have h : (0:ℝ) < p.dt := Rat.cast_pos.mpr hd
  let u := (t-(p.start:ℝ))/(p.dt:ℝ)
  have x : 0 ≤ u := div_nonneg (sub_nonneg.mpr lo) h.le
  have y : u ≤ 1 := (div_le_one h).mpr (by
    simp only [dt,Rat.cast_sub]
    exact sub_le_sub_right hi _)
  have m : p.curve.clock u = (p.dt:ℝ)*u := by
    simp only [Cubic.clock,Cubic.blendR,ha,hb,hc,he,Rat.cast_zero,
      Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
    ring
  rw [show (p.dt:ℝ)*u = t-p.start from mul_div_cancel₀ _ h.ne'] at m
  have z := p.curve.uniform p.chord x y
  rw [m] at z
  exact z

/-- A closed-interval comparison in world time. -/
def agrees (p : Span) (s : AxisLaw) (t₀ finish eps : Rat) : Bool :=
  let margin := eps - p.curve.bound p.chord
  let q := Affine.offset s (p.start - t₀)
  if p.stop < t₀ ∨ finish < p.start then true
  else decide (Affine.close p.chord q margin (max p.start t₀ - p.start) ∧
               Affine.close p.chord q margin (min p.stop finish - p.start))

theorem overlap {p : Span} {s : AxisLaw} {t₀ finish eps : Rat}
    (hp : p.legal = true) (hs : s.accel = 0) (ok : p.agrees s t₀ finish eps = true)
    (t : ℝ) (h₀ : (p.start:ℝ) ≤ t) (h₁ : t ≤ p.stop)
    (h₂ : (t₀:ℝ) ≤ t) (h₃ : t ≤ finish) :
    |p.sample t - s.position (t-t₀)| ≤ (eps:ℝ) := by
  have a : ¬(p.stop < t₀ ∨ finish < p.start) := by
    rintro (h|h)
    · exact not_lt_of_ge (h₂.trans h₁) (Rat.cast_lt.mpr h)
    · exact not_lt_of_ge (h₀.trans h₃) (Rat.cast_lt.mpr h)
  simp only [agrees,if_neg a,decide_eq_true_eq] at ok
  have low : ((max p.start t₀ - p.start : Rat):ℝ) ≤ t - p.start := by
    rw [Rat.cast_sub]
    apply sub_le_sub_right
    rw [max_def]
    split <;> assumption
  have high : t-(p.start:ℝ) ≤ ((min p.stop finish - p.start : Rat):ℝ) := by
    rw [Rat.cast_sub]
    apply sub_le_sub_right
    rw [min_def]
    split <;> assumption
  have h := Affine.between (a:=p.chord) (b:=Affine.offset s (p.start-t₀))
    rfl rfl ok.1 ok.2 _ low high
  rw [Affine.position s hs,Rat.cast_sub] at h
  have g := local_bound hp h₀ h₁
  exact (abs_sub_le _ (p.chord.position (t-p.start)) _).trans (by linarith)

def covers : List Span → Rat → Rat → Bool
  | [],_,_ => false
  | p::ps,a,b =>
    (decide (p.start = a) && p.legal) &&
      if ps.isEmpty then decide (p.stop = b)
      else covers ps p.stop b

theorem coverage {ps : List Span} {a b : Rat} (ok : covers ps a b = true) :
    (∀ p ∈ ps, p.legal = true) ∧
    ∀ t : ℝ, (a:ℝ) ≤ t → t ≤ b → ∃ p ∈ ps, (p.start:ℝ) ≤ t ∧ t ≤ p.stop := by
  induction ps generalizing a with
  | nil => simp [covers] at ok
  | cons p ps ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨rfl,hp⟩,h⟩ := ok
    by_cases e : ps.isEmpty = true
    · rw [if_pos e,decide_eq_true_eq] at h
      have ep : ps = [] := List.isEmpty_iff.mp e
      subst b
      subst ps
      exact ⟨by simp [hp], fun t lo hi => ⟨p,by simp,lo,hi⟩⟩
    · rw [if_neg e] at h
      obtain ⟨legal,total⟩ := ih h
      refine ⟨List.forall_mem_cons.mpr ⟨hp,legal⟩,?_⟩
      intro t lo hi
      rcases le_total t (p.stop:ℝ) with a|a
      · exact ⟨p,by simp,lo,a⟩
      obtain ⟨q,mem,l,r⟩ := total t a hi
      exact ⟨q,List.mem_cons_of_mem _ mem,l,r⟩
end Span
end MotionLab
