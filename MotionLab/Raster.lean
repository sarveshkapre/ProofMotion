import ProofMotion.Channel

/-!
A video observation is a point on a projected 1D trajectory. Given four
equally spaced times in one free flight, with a fixed affine camera, a
constant acceleration would make the projected coordinate quadratic.
These statements are conditional on the measured centres and their error
budget. Neither the codec nor any pixel extractor is axiomatized as exact.
-/

namespace MotionLab.Raster
open ProofMotion

/-- The index can start at any phase. Scaling or translating time only
changes the three coefficients, as does any affine projection. -/
def quad (a b c n : ℝ) : ℝ := a + b*n + c*n^2

theorem projected (a b c t dt scale offset : ℝ) :
    ∃ x y z : ℝ, ∀ n : ℝ, offset + scale * quad a b c (t+dt*n) = quad x y z n := by
  refine ⟨offset+scale*quad a b c t,scale*(b+2*c*t)*dt,scale*c*dt^2,?_⟩
  intro n
  unfold quad
  ring

def Fits (a b c d e : ℝ) : Prop :=
  ∃ x y z : ℝ, |quad x y z 0 - a| ≤ e ∧ |quad x y z 1 - b| ≤ e ∧
    |quad x y z 2 - c| ≤ e ∧ |quad x y z 3 - d| ≤ e

/-- Sharp minimax error for four equally spaced observations, including
the equality case. Alternating perturbations attain the bound. -/
theorem minimax (a b c d e : ℝ) : Fits a b c d e ↔ |d - 3*c + 3*b - a| ≤ 8*e := by
  constructor
  · rintro ⟨x,y,z,h0,h1,h2,h3⟩
    simp only [abs_le,quad] at *
    constructor <;> linarith
  · intro h
    let k := (d - 3*c + 3*b - a)/8
    have hk : |k| ≤ e := by
      rw [abs_le] at h ⊢
      unfold k
      constructor <;> linarith
    let x := a+k
    let y := b-k
    let z := c+k
    let m := (4*y-3*x-z)/2
    let n := (x-2*y+z)/2
    have i0 : quad x m n 0 - a = k := by unfold quad m n x y z; ring
    have i1 : quad x m n 1 - b = -k := by unfold quad m n x y z; ring
    have i2 : quad x m n 2 - c = k := by unfold quad m n x y z; ring
    have i3 : quad x m n 3 - d = -k := by unfold quad m n x y z k; ring
    exact ⟨x,m,n,by rw [i0]; exact hk,by rw [i1,abs_neg]; exact hk,
      by rw [i2]; exact hk,by rw [i3,abs_neg]; exact hk⟩

structure Window where
  i : Nat
  j : Nat
  k : Nat
  l : Nat
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving Repr

def Window.spaced (p : Window) : Prop :=
  p.i < p.j ∧ p.j - p.i = p.k - p.j ∧ p.k - p.j = p.l - p.k

instance (p : Window) : Decidable p.spaced := by unfold Window.spaced; infer_instance

def Window.canFit (p : Window) (e : Rat) : Prop := Fits p.a p.b p.c p.d e

def Window.good (p : Window) (e : Rat) : Bool :=
  let v := p.d - 3*p.c + 3*p.b - p.a
  decide (-(8*e) ≤ v ∧ v ≤ 8*e)

theorem Window.iff_fit (p : Window) (e : Rat) :
    p.good e = true ↔ p.canFit e := by
  simp only [good,decide_eq_true_eq,canFit,minimax,abs_le]
  norm_cast

def Window.failure (p : Window) (e : Rat) : Bool :=
  decide p.spaced && !p.good e

def Window.pass (p : Window) (e : Rat) : Bool :=
  decide p.spaced && p.good e

theorem reject {ps : List Window} {e : Rat} (h : ps.all (·.failure e) = true) :
    ∀ p ∈ ps, p.spaced ∧ ¬ p.canFit e := by
  simp only [List.all_eq_true,Window.failure,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true] at h
  intro p hp
  have rr := h p hp
  refine ⟨rr.1,fun a => ?_⟩
  have b := (p.iff_fit e).mpr a
  have bad := rr.2
  simp [b] at bad

theorem accept {ps : List Window} {e : Rat} (h : ps.all (·.pass e) = true) :
    ∀ p ∈ ps, p.spaced ∧ p.canFit e := by
  simp only [List.all_eq_true,Window.pass,Bool.and_eq_true,decide_eq_true_eq,Window.iff_fit] at h
  exact h
end MotionLab.Raster
