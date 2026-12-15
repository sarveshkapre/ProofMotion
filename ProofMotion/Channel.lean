import ProofMotion.Cubic
import ProofMotion.Dynamics

/-! A position channel has a separate cubic clock. Ordered handles give
a continuous one-to-one parametrization of every physical time in the
segment, even if its speed vanishes at an endpoint. -/
namespace ProofMotion
noncomputable section

def AxisLaw.position (s : AxisLaw) (t : ℝ) := (s.pos:ℝ) + t*s.vel + t^2*s.accel/2
def State.axisLaw (s : State) (g : Q3) (k : Axis) : AxisLaw :=
  ⟨s.pos.coord k,s.vel.coord k,g.coord k⟩

theorem State.axisLaw_exact (s : State) (g : Q3) (k : Axis) (t : ℝ) :
    (s.axisLaw g k).position t = ((s.flow g).path t).coord k := by
  cases k <;> simp [AxisLaw.position,axisLaw,V3.coord,flow,Flow.path,V3.along] <;> ring

namespace Cubic
def blendR (a b c d u : ℝ) :=
  a*(1-u)^3+3*b*(1-u)^2*u+3*c*(1-u)*u^2+d*u^3
def clock (p : Cubic) := blendR p.a.time p.b.time p.c.time p.d.time
def value (p : Cubic) := blendR p.a.pos p.b.pos p.c.pos p.d.pos

theorem sample_exact (p : Cubic) (u : Rat) :
    ((p.sample u).time:ℝ) = p.clock u ∧ ((p.sample u).pos:ℝ) = p.value u := by
  simp [sample,blend,clock,value,blendR]
  constructor <;> ring

theorem error_exact (p : Cubic) (s : AxisLaw) (u : Rat) :
    (p.error s u:ℝ) = p.value u - s.position (p.clock u) := by
  simp only [error,AxisLaw.atTime,AxisLaw.position,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,(sample_exact p u).1,(sample_exact p u).2]
  ring

variable {p : Cubic} {dt : Rat}

private theorem time_data (h : p.valid dt = true) :
    0 < (dt:ℝ) ∧ (p.a.time:ℝ) = 0 ∧ 0 ≤ (p.b.time:ℝ) ∧ (p.b.time:ℝ) ≤ p.c.time ∧
    (p.c.time:ℝ) ≤ dt ∧ (p.d.time:ℝ) = dt := by
  rw [valid,decide_eq_true_eq] at h
  exact_mod_cast h

private theorem clock_form (h : p.valid dt = true) (u : ℝ) :
    p.clock u = p.b.time*(1-(1-u)^3) + (p.c.time-(p.b.time:ℝ))*(u^2*(3-2*u)) +
                ((dt:ℝ)-p.c.time)*u^3 := by
  obtain ⟨_,ha,_,_,_,hd⟩ := time_data h
  rw [clock,blendR,ha,hd]
  ring

private theorem smooth_increasing {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (lt : u < v) :
    u^2*(3-2*u) < v^2*(3-2*v) := by
  have a := mul_pos (lt_of_le_of_lt hu lt) (sub_pos.mpr (lt_of_lt_of_le lt hv))
  have b := mul_nonneg hu (sub_nonneg.mpr hv)
  have c := mul_nonneg hu (sub_nonneg.mpr (lt_of_lt_of_le lt hv).le)
  have d := mul_nonneg (lt_of_le_of_lt hu lt).le (sub_nonneg.mpr hv)
  have e : 0 < 3*(u+v)-2*(u^2+u*v+v^2) := by linarith
  linarith [mul_pos (sub_pos.mpr lt) e]

theorem monotone (h : p.valid dt = true) : StrictMonoOn p.clock (Set.Icc 0 1) := by
  rintro u ⟨hu,_⟩ v ⟨_,hv⟩ lt
  obtain ⟨ht,_,hb,bc,cd,_⟩ := time_data h
  have A := sub_lt_sub_left (pow_lt_pow_left₀ (sub_lt_sub_left lt (1:ℝ))
    (sub_nonneg.mpr hv) (by decide : 3 ≠ (0:Nat))) 1
  have B := smooth_increasing hu hv lt
  have C := pow_lt_pow_left₀ lt hu (by decide : 3 ≠ (0:Nat))
  have wa := mul_le_mul_of_nonneg_left A.le hb
  have wb := mul_le_mul_of_nonneg_left B.le (sub_nonneg.mpr bc)
  have wc := mul_le_mul_of_nonneg_left C.le (sub_nonneg.mpr cd)
  rw [clock_form h,clock_form h]
  rcases hb.eq_or_lt with e|e
  · rcases bc.eq_or_lt with f|f
    · have k : (p.c.time:ℝ) < dt := by linarith
      exact add_lt_add_of_le_of_lt (add_le_add wa wb) (mul_lt_mul_of_pos_left C (sub_pos.mpr k))
    · exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt wa
        (mul_lt_mul_of_pos_left B (sub_pos.mpr f))) wc
  · exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left A e) wb) wc

theorem timeline (h : p.valid dt = true) : Set.BijOn p.clock (Set.Icc 0 1) (Set.Icc 0 dt) := by
  have a : p.clock 0 = 0 := by rw [clock_form h]; ring
  have b : p.clock 1 = dt := by rw [clock_form h]; ring
  have c : Continuous p.clock := by unfold clock blendR; fun_prop
  have m := (monotone h).monotoneOn
  refine ⟨?_,(monotone h).injOn,?_⟩
  · intro x hx
    refine ⟨?_,?_⟩
    · exact a.ge.trans (m (show 0 ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) hx hx.1)
    · exact (m hx (show 1 ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩) hx.2).trans b.le
  · intro t ht
    apply intermediate_value_Icc zero_le_one c.continuousOn
    rwa [a,b]
end Cubic

theorem AxisLaw.fit_exact (s : AxisLaw) {dt : Rat} (ht : 0 < dt) :
    (s.fit dt).valid dt = true ∧
    ∀ u : ℝ, (s.fit dt).clock u = u*dt ∧ (s.fit dt).value u = s.position (u*dt) := by
  constructor
  · simp only [Cubic.valid,fit,decide_eq_true_eq]
    refine ⟨ht,True.intro,by positivity,by linarith,by linarith,True.intro⟩
  · intro u
    simp [fit,Cubic.clock,Cubic.value,Cubic.blendR,position,atTime]
    constructor <;> ring
end
end ProofMotion
