import ProofMotion.GridProof
import BrokenCircle.Repair

namespace BrokenCircle
open ProofMotion
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
def audioRate : Nat := 48000
def slowedLagKey := 900*late/early

theorem audio_samples :
    Grid.nearest early audioRate = 30650 ∧ Grid.nearest late audioRate = 32192 ∧
    Grid.nearest slowedLagKey audioRate = 1512429 ∧
    Grid.atOrAfter early 30 = 20 ∧ Grid.atOrAfter late 30 = 21 ∧
    Grid.atOrAfter slowedLagKey 30 = 946 := by
  have aux (s : Rat) (k j : Nat)
      (h : let n := s*k*k
           j^2 ≤ n.num.natAbs / n.den ∧ n.num.natAbs / n.den < (j+1)^2) :
      Grid.before s k = j := (Nat.eq_sqrt'.mpr h).symm
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [Grid.nearest,aux early _ 61300 (by decide +kernel)]
  · rw [Grid.nearest,aux late _ 64384 (by decide +kernel)]
  · rw [Grid.nearest,aux slowedLagKey _ 3024857 (by decide +kernel)]
  · rw [Grid.atOrAfter,aux early _ 19 (by decide +kernel)]
    decide +kernel
  · rw [Grid.atOrAfter,aux late _ 20 (by decide +kernel)]
    decide +kernel
  · rw [Grid.atOrAfter,aux slowedLagKey _ 945 (by decide +kernel)]
    decide +kernel

theorem resumed_clock :
    32 + Real.sqrt (slowedLagKey:ℝ) =
    62 + 30*(Real.sqrt late - Real.sqrt early)/Real.sqrt early := by
  have he : (0:ℝ) < early := Rat.cast_pos.mpr (by decide +kernel)
  have hl : (0:ℝ) < late := Rat.cast_pos.mpr (by decide +kernel)
  have hp := Real.sqrt_pos.2 he
  rw [slowedLagKey,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Real.sqrt_div (by positivity),
      Real.sqrt_mul (by positivity),show Real.sqrt 900 = 30 by
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 900),Real.sqrt_nonneg 900]]
  field_simp
  ring

theorem audio_samples_real :
    |Real.sqrt early*48000-30650| ≤ 1/2 ∧ |Real.sqrt late*48000-32192| ≤ 1/2 ∧
    |(62+30*(Real.sqrt late-Real.sqrt early)/Real.sqrt early)*48000-3048429| ≤ 1/2 := by
  have a := Grid.nearest_bounds (s:=early) (by decide +kernel) audioRate
  have b := Grid.nearest_bounds (s:=late) (by decide +kernel) audioRate
  have c := Grid.nearest_bounds (s:=slowedLagKey) (by decide +kernel) audioRate
  rw [audio_samples.1] at a
  rw [audio_samples.2.1] at b
  rw [audio_samples.2.2.1] at c
  rw [← resumed_clock]
  norm_num [audioRate] at a b c
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem shortest :
    ∀ a ∈ unchanged, displaced.delta.sq < a.delta.sq := by decide +kernel
end BrokenCircle
