import ProofMotion.Packed

namespace TapeChecks
open ProofMotion ProofMotion.Tape
set_option maxRecDepth 20000
def w : ProofMotion.System := ⟨⟨0,0,-2⟩,[⟨⟨0,0,1⟩,⟨0,0,0⟩,0⟩]⟩
def c : Clock := ⟨1,0,1/2⟩
def tick : Tick := ⟨4,0,0,1⟩
def tracks : List Track := [⟨4,1,⟨0,0,1⟩,⟨0,0,0⟩⟩]
def single (z : Nat) : Nat := (base+z)*base*base
def frames := [single 1065353216, single 1061158912, single 0] -- 1, 0.75, 0

theorem exact_recording : Matches 10000000 w c 0 frames :=
  replay_sound (k:=tick) (vs:=tracks) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem direct : Matches 10000000 w c 0 frames :=
  sound (by decide) (by decide +kernel) (by decide +kernel)
theorem one_bad_coordinate :
    replay 10000000 tick tracks 0 [single 1065353216,single 1061158920,single 0] = false :=
  by decide +kernel
theorem stale_clock : tick.valid {c with step:=1/3} = false := by decide +kernel
theorem stale_compilation :
    validate w.field tick.d [⟨5,1,⟨0,0,1⟩,⟨0,0,0⟩⟩] w.guides = false := by decide +kernel
theorem missing_center : packedRow 10000000 4 1 tracks = false := by decide +kernel
theorem extra_center : packedRow 10000000 4 (single 0 * base^3) tracks = false := by decide +kernel
theorem reject_nan : checkInt 1 2143289344 1 0 = false := by decide +kernel
theorem reject_inf : checkInt 1 4286578688 1 0 = false := by decide +kernel
theorem signed_zero : checkInt 10000000 2147483648 1 0 = true := by decide +kernel
theorem minimum_subnormal : checkInt 10000000 1 (2^149) 1 = true := by decide +kernel
theorem reject_wrong_order :
    replay 10000000 tick tracks 0 [single 0,single 1061158912,single 1065353216] = false :=
  by decide +kernel

#print axioms exact_recording
#print axioms one_bad_coordinate
#print axioms direct
end TapeChecks
