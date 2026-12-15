import BrokenCircle.Theatre
import ProofMotion.Observation

/-! A joint property of the two strips extracted from the saved movie.
This proof works in the world-space x,z profile before rendering. It
does not assume that any pixels have been drawn. -/
namespace BrokenCircle
open ProofMotion V3 Tape
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

def depth (i : Fin 5) : Rat := (7 * (i.val:Rat) - 14) / 25
def actual (v : Take) (i : Fin 5) : Guide := (v.world.guides[i.val]?).getD original
def meter (i : Fin 5) : Nat := if i.val = 0 then 1 else 0
def meterLane (v : Take) (i : Fin 5) : Guide :=
  if i.val = 0 then gauge 1 (if v = .changed then 353/320 else 1) else gauge 0 1
def key (v : Take) (i : Fin 5) : Rat :=
  if i.val = 0 then (if v = .changed then late else early) else early

theorem layout (v : Take) :
    ∀ i : Fin 5, v.world.guides[i.val]? = some (actual v i) ∧
      v.indicators.guides[meter i]? = some (meterLane v i) ∧
      (actual v i).valid gravity = true ∧
      (actual v i).event gravity = key v i ∧
      (actual v i).start.y = (actual v i).stop.y ∧
      (actual v i).stop = ⟨0,depth i,0⟩ := by
  cases v <;> decide +kernel

noncomputable section

theorem meter_exact (v : Take) (i : Fin 5) (t : ℝ) :
    ((meterLane v i).position v.indicators.field t).z =
      max 0 (ringRadius (981/100) (key v i) (t^2)) := by
  have h : v.indicators.field = zfield := rfl
  rw [h,meterLane,key]
  split
  · exact (readouts v t).2
  · exact (readouts v t).1

def epsilon : ℝ := 1 / 10000000
def InLanes (p : Nat) : Prop :=
  ∀ i : Fin 5, |(observed p i.val).y - depth i| ≤ epsilon

def InProfile (p q : Nat) : Prop :=
  ∀ i : Fin 5, let a := observed p i.val
               let r := (observed q (meter i)).z
               |range2 a.x (a.z-r) - r| ≤ 4*epsilon

/-- The test concerns each observed binary32 coordinate and the associated
observed radius, not just the ideal mathematical state. -/
theorem visible {v : Take} {t : ℝ} {p q : Nat}
    (a : Row 10000000 p (v.world.positions t)) (b : Row 10000000 q (v.indicators.positions t)) :
    InLanes p ∧ InProfile p q := by
  have hw : v.world.field = gravity := by cases v <;> rfl
  have e : 1 / ((10000000:Nat):ℝ) = epsilon := by norm_num [epsilon]
  have claim (i : Fin 5) :
      |(observed p i.val).y - depth i| ≤ epsilon ∧
      (let z := observed p i.val
       let r := (observed q (meter i)).z
       |range2 z.x (z.z-r) - r| ≤ 4*epsilon) := by
    obtain ⟨ai,bi,hv,he,hy,hs⟩ := layout v i
    have aa := point_error (slot_at (i:=i.val) (x:=(actual v i).position v.world.field t) a
      (by simp [System.positions,ai]))
    have bb := point_error (slot_at (i:=meter i) (x:=(meterLane v i).position v.indicators.field t) b
      (by simp [System.positions,bi]))
    rw [hw,e] at aa
    rw [e] at bb
    have hd := Guide.depth_constant (g:=gravity) hy (t^2)
    rw [hs,sub_y,real_y,sub_eq_zero] at hd
    have hy' : ((actual v i).position gravity t).y = (depth i:ℝ) := hd
    refine ⟨by rw [← hy'];exact aa.2.1,?_⟩
    have on := Guide.clamped_circle (g:=981/100) hv (by decide +kernel) hy t
    change InRing ((actual v i).position gravity t - (actual v i).stop.real)
      (max 0 (ringRadius (981/100) ((actual v i).event gravity) (t^2))) at on
    rw [he,hs] at on
    simp only [InRing,sub_x,sub_z,real_x,real_z,Rat.cast_zero,sub_zero] at on
    have hh := bb.2.2
    rw [meter_exact] at hh
    exact ring_observed (le_max_left _ _) on aa.1 aa.2.2 hh
  exact ⟨fun i => (claim i).1,fun i => (claim i).2⟩

/-- This remains true even for linear interpolation or a hold between
any two samples. It only certifies separation, not interpolation dynamics. -/
theorem interpolation_clear {p q : Nat} (a : InLanes p) (b : InLanes q)
    {i j : Fin 5} (h : i.val < j.val) (u : ℝ) (hu : 0 ≤ u) (hv : u ≤ 1) :
    let y := fun k => (1-u)*(observed p k).y + u*(observed q k).y
    2799998/10000000 ≤ y j.val - y i.val := by
  have hij : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
  have f : (depth i:ℝ)+7/25 ≤ (depth j:ℝ) := by
    simp [depth]
    linarith
  have x := (abs_le.mp (affine_band (a i) (b i) hu hv)).2
  have z := (abs_le.mp (affine_band (a j) (b j) hu hv)).1
  unfold epsilon at x z
  dsimp only
  linarith

def Projected : List Clip → List Packet → Prop
  | [],[] => True
  | s::ss,(b,r,_)::ps =>
    (∀ f : Fin s.count, let p := b[f.val]?.getD 0
                        let q := r[f.val]?.getD 0
                        InLanes p ∧ InProfile p q) ∧ Projected ss ps
  | _,_ => False

theorem all_projected {ss : List Clip} {ps : List Packet} (h : Covers ss ps) : Projected ss ps := by
  induction ss generalizing ps with
  | nil => cases ps <;> simp_all [Covers,Projected]
  | cons s ss ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      rcases p with ⟨body,dial,base⟩
      obtain ⟨a,b,_,rest⟩ := h
      refine ⟨fun i => ?_,ih rest⟩
      have ha : i.val < body.length := by rw [a.length]; exact i.isLt
      have hb : i.val < dial.length := by rw [b.length]; exact i.isLt
      dsimp only
      rw [List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.getD_some,Option.getD_some]
      exact visible (v:=s.take) (a.frame i) (b.frame i)
end
end BrokenCircle
