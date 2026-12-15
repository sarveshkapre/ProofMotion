import ProofMesh.Spec.Inspection

/-! Geometry-only binary little-endian PLY 1.0. This relation consumes the
entire file and relates its stored binary32 coordinates and uint32 face indices
to a particular rational mesh. Header counts come from that same mesh. -/
namespace ProofMesh.PLY

private def ascii (s : String) : List Nat := s.toList.map Char.toNat

private def header (comments : List (List Nat)) (mesh : Mesh) : List Nat :=
  ascii "ply\nformat binary_little_endian 1.0\n" ++
  comments.flatMap (fun c => ascii "comment " ++ c ++ [10]) ++
  ascii ("element vertex " ++ toString mesh.vertices.size ++
         "\nproperty float x\nproperty float y\nproperty float z\nelement face " ++
         toString mesh.faces.length ++ "\nproperty list uchar uint vertex_indices\nend_header\n")

private def word (a b c d : Nat) := a + 256 * (b + 256 * (c + 256 * d))

/-- Exact finite IEEE binary32 value multiplied by 2^149, including subnormals. -/
def scaledBinary32 (w : Nat) : Option Int := do
  let exponent := (w / 2^23) % 256
  guard (exponent < 255)
  let fraction : Nat := w % 2^23
  let magnitude : Nat := if exponent = 0 then fraction else (2^23 + fraction) * 2^(exponent - 1)
  return if w < 2^31 then (magnitude : Int) else -(magnitude : Int)

private def coordMatches (w denominator : Nat) (numerator : Int) : Bool :=
  match scaledBinary32 w with
  | none => false
  | some value => value * (denominator : Int) == numerator * (2^149 : Int)

private def vertices (denominator : Nat) : List V3 → List Nat → Option (List Nat)
  | [], bytes => some bytes
  | p :: ps, a::b::c::d::e::f::g::h::i::j::k::l::rest => do
    guard (coordMatches (word a b c d) denominator p.x &&
           coordMatches (word e f g h) denominator p.y &&
           coordMatches (word i j k l) denominator p.z)
    vertices denominator ps rest
  | _, _ => none

private def faces : List Face → List Nat → Bool
  | [], bytes => bytes.isEmpty
  | p :: ps, 3::a::b::c::d::e::f::g::h::i::j::k::l::rest =>
    word a b c d == p.a && word e f g h == p.b && word i j k l == p.c && faces ps rest
  | _, _ => false

/-- True exactly when the given byte sequence has this profile's header and
the sequential vertex and face records represent the supplied mesh. -/
def matchesFile (bytes : List Nat) (comments : List (List Nat)) (mesh : Mesh) : Bool := Id.run do
  if mesh.denominator == 0 || !(bytes.all (· < 256)) then return false
  if !(comments.all fun c => c.all fun b => 32 ≤ b && b ≤ 126) then return false
  let preamble := header comments mesh
  if !(preamble.isPrefixOf bytes) then return false
  match vertices mesh.denominator mesh.vertices.toList (bytes.drop preamble.length) with
  | none => return false
  | some remaining => return faces mesh.faces remaining

end ProofMesh.PLY
