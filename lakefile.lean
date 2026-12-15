import Lake
open Lake DSL

package ProofMotion where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.15.0-patch1"

lean_lib ProofMesh

@[default_target] lean_lib ProofMotion

@[default_target] lean_exe proofmotion where
  root := `Main
  -- Prefer Apple's linker on macOS. The old bundled lld in Lean 4.15
  -- emits Mach-O section flags rejected by recent versions of dyld.
  moreLinkArgs := if System.Platform.isOSX then #["--ld-path=/usr/bin/ld"] else #[]

lean_lib BrokenCircle

lean_lib MotionLab

lean_exe emit where
  root := `Emit
  moreLinkArgs := if System.Platform.isOSX then #["--ld-path=/usr/bin/ld"] else #[]
