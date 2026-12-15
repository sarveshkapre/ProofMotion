import ProofMotion.Entry
import ProofMotion.Dynamics
import ProofMotion.Impact

/-! An executable collision response at a proposed rational time.
For a common field, a contact with inward normal speed certifies
first contact. The outgoing continuation cannot penetrate. -/
namespace ProofMotion
open V3

structure BounceSpec (a b : State) (g : Q3) (ra rb ma mb e t : Rat) (c : Impact) : Prop where
  time : 0 ≤ t
  radii : 0 ≤ ra ∧ 0 ≤ rb
  constraints : c.admissible = true
  parameters : c.massA = ma ∧ c.massB = mb ∧ c.restitution = e
  incoming : c.va = (a.step g t).vel ∧ c.vb = (b.step g t).vel
  normal : c.normal = (a.step g t).pos-(b.step g t).pos
  gap : c.normal.sq = (ra+rb)^2

theorem bounce_spec {a b : State} {g : Q3} {ra rb ma mb e t : Rat} {c : Impact}
    (h : bounce a b g ra rb ma mb e t = some c) : BounceSpec a b g ra rb ma mb e t c := by
  simp only [bounce] at h
  split at h
  next ok =>
    cases Option.some.inj h
    obtain ⟨ht,ha,hb,hs,hc⟩ := ok
    exact ⟨ht,⟨ha,hb⟩,hc,⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,rfl,by rw [pow_two]; exact hs⟩
  next _ => contradiction

namespace BounceSpec
variable {a b : State} {g : Q3} {ra rb ma mb e t : Rat} {c : Impact}
variable (ok : BounceSpec a b g ra rb ma mb e t c)
include ok

theorem trajectory (u : ℝ) :
    (a.flow g).path u - (b.flow g).path u =
      c.normal.real.along (c.va-c.vb).real (u-t) := by
  rw [State.relative,ok.normal,ok.incoming.1,ok.incoming.2]
  ext <;> simp [State.step,along] <;> ring

theorem at_contact :
    ((a.flow g).path t).dist2 ((b.flow g).path t) = ((ra:ℝ)+rb)^2 := by
  rw [dist2,ok.trajectory,sq_along,← real_sq,ok.gap]
  simp [pow_two]

theorem first_contact (u : ℝ) (hu : u < t) :
    ((ra:ℝ)+rb)^2 < ((a.flow g).path u).dist2 ((b.flow g).path u) := by
  have hin := (Impact.admissible_iff.mp ok.constraints).2.2.2.2.2
  have hv : c.normal.real.dot (c.va-c.vb).real < 0 := by
    rw [dot_symm,← real_dot]; exact (Rat.cast_lt_zero (K:=ℝ)).mpr hin
  have h1 := mul_pos_of_neg_of_neg (sub_neg.mpr hu) hv
  have h2 := mul_nonneg (_root_.sq_nonneg (u-(t:ℝ))) (V3.sq_nonneg (c.va-c.vb).real)
  rw [dist2,ok.trajectory,sq_along,← real_sq,ok.gap]
  simp only [pow_two,Rat.cast_mul,Rat.cast_add] at *
  linarith

theorem no_penetration (u : ℝ) (hu : 0 ≤ u) :
    let A : State := ⟨(a.step g t).pos,c.outA⟩
    let B : State := ⟨(b.step g t).pos,c.outB⟩
    ((ra:ℝ)+rb)^2 ≤ ((A.flow g).path u).dist2 ((B.flow g).path u) := by
  have hv : 0 ≤ c.normal.real.dot (c.outA-c.outB).real := by
    rw [dot_symm,← real_dot]; exact Rat.cast_nonneg.mpr (Impact.separating ok.constraints)
  have h1 := mul_nonneg hu hv
  have h2 := mul_nonneg (_root_.sq_nonneg u) (V3.sq_nonneg (c.outA-c.outB).real)
  dsimp only
  rw [dist2,State.relative]
  change _ ≤ (V3.along ((a.step g t).pos-(b.step g t).pos).real (c.outA-c.outB).real u).sq
  rw [← ok.normal,sq_along,← real_sq,ok.gap]
  simp only [pow_two,Rat.cast_mul,Rat.cast_add] at *
  linarith

theorem angular_momentum (o : Q3) :
    let u := (a.step g t).pos-o
    let v := (b.step g t).pos-o
    u.cross (scale ma c.outA) + v.cross (scale mb c.outB) =
      u.cross (scale ma c.va) + v.cross (scale mb c.vb) := by
  obtain ⟨hp,hq,_⟩ := Impact.admissible_iff.mp ok.constraints
  have hA : scale ma c.outA = scale ma c.va+c.impulse := by
    rw [← ok.parameters.1]
    ext <;> simp [Impact.outA] <;> field_simp <;> ring
  have hB : scale mb c.outB = scale mb c.vb-c.impulse := by
    rw [← ok.parameters.2.1]
    ext <;> simp [Impact.outB] <;> field_simp <;> ring
  dsimp only
  rw [hA,hB]
  generalize hi : -((1+c.restitution)*c.incoming*c.massA*c.massB) /
    ((c.massA+c.massB)*c.normal.sq) = z
  have hJ : c.impulse = scale z ((a.step g t).pos-(b.step g t).pos) := by
    rw [← ok.normal,← hi]; rfl
  rw [hJ]
  ext <;> simp [cross] <;> ring

end BounceSpec
end ProofMotion
