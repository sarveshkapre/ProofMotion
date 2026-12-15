import ProofMotion.Channel

/-! Position error at all real subframes. The seven coefficients of the
residual polynomial give a convex-hull bound. Rejection uses an actual
rational counterexample. A loose bound alone is never called a violation. -/
namespace ProofMotion.Cubic
noncomputable section

theorem magnitude_exact (r : Rat) : (magnitude r:ℝ) = |(r:ℝ)| := by
  unfold magnitude
  split
  next h => exact (abs_of_nonneg (Rat.cast_nonneg.mpr h)).symm
  next h => rw [Rat.cast_neg,abs_of_neg (Rat.cast_lt_zero.mpr (lt_of_not_ge h))]

theorem cap_bound (xs : List Rat) : ∀ x ∈ xs, |(x:ℝ)| ≤ (cap xs:ℝ) := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have h : magnitude a ≤ cap (a::l) ∧ cap l ≤ cap (a::l) := by
      rw [cap]; split <;> constructor <;> linarith
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · rw [← magnitude_exact];exact Rat.cast_le.mpr h.1
    · exact (ih x hx).trans (Rat.cast_le.mpr h.2)

/-- A degree-six Bernstein combination is bounded by the largest magnitude. -/
def sixth (a b c d e f g u : ℝ) :=
  (1-u)^6*a + 6*(1-u)^5*u*b + 15*(1-u)^4*u^2*c + 20*(1-u)^3*u^3*d +
  15*(1-u)^2*u^4*e + 6*(1-u)*u^5*f + u^6*g

private theorem bounded {a b c d e f g m u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (ha : |a| ≤ m) (hb : |b| ≤ m) (hc : |c| ≤ m) (hd : |d| ≤ m)
    (he : |e| ≤ m) (hf : |f| ≤ m) (hg : |g| ≤ m) :
    |sixth a b c d e f g u| ≤ m := by
  have v := sub_nonneg.mpr hv
  have part (w x : ℝ) (hw : 0 ≤ w) (hx : |x| ≤ m) :
      w*(-m) ≤ w*x ∧ w*x ≤ w*m :=
    ⟨mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hw,mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hw⟩
  have A := part ((1-u)^6) a (by positivity) ha
  have B := part (6*(1-u)^5*u) b (by positivity) hb
  have C := part (15*(1-u)^4*u^2) c (by positivity) hc
  have D := part (20*(1-u)^3*u^3) d (by positivity) hd
  have E := part (15*(1-u)^2*u^4) e (by positivity) he
  have F := part (6*(1-u)*u^5) f (by positivity) hf
  have G := part (u^6) g (by positivity) hg
  have one (x : ℝ) : sixth x x x x x x x u = x := by unfold sixth; ring
  rw [abs_le]
  constructor
  · calc
      -m = sixth (-m) (-m) (-m) (-m) (-m) (-m) (-m) u := (one _).symm
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add A.1 B.1) C.1) D.1) E.1) F.1) G.1
  · calc
      _ ≤ sixth m m m m m m m u := add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add A.2 B.2) C.2) D.2) E.2) F.2) G.2
      _ = m := one m

set_option maxHeartbeats 4000000 in
theorem identity (p : Cubic) (s : AxisLaw) (u : ℝ) :
    let e := residual s
    p.value u - s.position (p.clock u) =
    sixth (e p.a p.a) (e p.a p.b) ((2*e p.a p.c+3*e p.b p.b)/5:Rat)
      ((e p.a p.d+9*e p.b p.c)/10:Rat) ((2*e p.b p.d+3*e p.c p.c)/5:Rat)
      (e p.c p.d) (e p.d p.d) u := by
  simp only [value,AxisLaw.position,clock,blendR,sixth,residual,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_add]
  ring

theorem uniform (p : Cubic) (s : AxisLaw) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1) :
    |p.value u - s.position (p.clock u)| ≤ (p.bound s:ℝ) := by
  have all := cap_bound (p.coefficients s)
  simp only [coefficients,List.forall_mem_cons] at all
  obtain ⟨a,b,c,d,e,f,g,_⟩ := all
  rw [identity]
  exact bounded hu hv a b c d e f g

def Sound (p : Cubic) (s : AxisLaw) (tol : Rat) : Result → Prop
  | .certified => ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |p.value u - s.position (p.clock u)| ≤ (tol:ℝ)
  | .violated r => 0 ≤ r ∧ r ≤ 1 ∧ (tol:ℝ) < |p.value r - s.position (p.clock r)|
  | .unresolved => True

theorem sound (p : Cubic) (s : AxisLaw) (tol : Rat) : p.Sound s tol (p.assess s tol) := by
  rw [assess]
  split
  next h => exact fun _ lo hi => (uniform p s lo hi).trans (Rat.cast_le.mpr h)
  split
  next u e =>
    have data : ∀ x ∈ probes, 0 ≤ x ∧ x ≤ 1 := by decide +kernel
    have m := data u (List.mem_of_find?_eq_some e)
    have b := List.find?_some e
    simp only [decide_eq_true_eq] at b
    refine ⟨m.1,m.2,?_⟩
    rw [← error_exact,← magnitude_exact]
    exact Rat.cast_lt.mpr b
  next => trivial

/-- Physical time is covered, uniquely. A passing channel tracks the
claimed constant-acceleration motion between the keys, not just at them. -/
theorem at_every_time {p : Cubic} {s : AxisLaw} {tol dt : Rat}
    (hv : p.valid dt = true) (h : p.assess s tol = .certified)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ dt) :
    ∃! u : ℝ, u ∈ Set.Icc 0 1 ∧ p.clock u = t ∧ |p.value u - s.position t| ≤ (tol:ℝ) := by
  have ok := sound p s tol
  rw [h] at ok
  obtain ⟨u,hu,ut⟩ := (timeline hv).2.2 (show t ∈ Set.Icc 0 (dt:ℝ) from ⟨lo,hi⟩)
  refine ⟨u,⟨hu,ut,?_⟩,?_⟩
  · rw [← ut]; exact ok u hu.1 hu.2
  · intro z hz
    exact (timeline hv).2.1 hz.1 hu (hz.2.1.trans ut.symm)

end
end ProofMotion.Cubic
