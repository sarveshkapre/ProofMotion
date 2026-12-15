import ProofMotion.Kernel

/-! Inverse design operations. A new start is solved on the same line
at a prescribed arrival time, leaving the field, stop and radius intact. -/
namespace ProofMotion

def Guide.retime (a : Guide) (g : Q3) (e : Rat) : Guide :=
  { a with start := a.stop - V3.scale (e / a.event g) a.delta }

def System.synchronize (w : System) (e : Rat) : System :=
  ⟨w.field,w.guides.map fun a => a.retime w.field e⟩
end ProofMotion
