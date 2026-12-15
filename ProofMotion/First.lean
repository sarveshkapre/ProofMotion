import ProofMotion.Entry
import ProofMotion.Continuous
import ProofMotion.Dynamics
import ProofMotion.Impact

/-! The earliest contact. Exact symbolic roots for a bounded linear
relative displacement and for both stages of a caught-guide sweep. -/
namespace ProofMotion
open V3
noncomputable section

def Surd.value (s : Surd) : ℝ := (s.offset:ℝ) - Real.sqrt s.radicand

/-- None excludes every hit. Some is an attained lower bound, even for
initial overlap, endpoint contact and isolated tangency. -/
def First (P : ℝ → Prop) (lo hi : ℝ) : Option Surd → Prop
  | none => ∀ t, lo ≤ t → t ≤ hi → ¬ P t
  | some s => 0 ≤ s.radicand ∧ lo ≤ s.value ∧ s.value ≤ hi ∧ P s.value ∧
      ∀ t, lo ≤ t → t ≤ hi → P t → s.value ≤ t

theorem First.change {P Q : ℝ → Prop} {l h : ℝ} {x : Option Surd}
    (hx : First P l h x) (he : ∀ t, l ≤ t → t ≤ h → (P t ↔ Q t)) : First Q l h x := by
  cases x with
  | none => exact fun t hl hh hq => hx t hl hh ((he t hl hh).mpr hq)
  | some s =>
    obtain ⟨a,b,c,d,e⟩ := hx
    exact ⟨a,b,c,(he _ b c).mp d,fun t hl hh hq => e t hl hh ((he t hl hh).mpr hq)⟩

theorem First.join {P : ℝ → Prop} {l m h : ℝ} {x y : Option Surd} (hl : l ≤ m) (hh : m ≤ h)
    (hx : First P l m x) (hy : First P m h y) : First P l h (x.orElse fun _ => y) := by
  cases x with
  | some s =>
    obtain ⟨a,b,c,d,e⟩ := hx
    refine ⟨a,b,c.trans hh,d,fun t ht _ hp => ?_⟩
    exact (le_total t m).elim (fun u => e t ht u hp) (fun u => c.trans u)
  | none =>
    cases y with
    | none =>
      intro t ht hu hp
      exact (le_total t m).elim (fun k => hx t ht k hp) (fun k => hy t k hu hp)
    | some s =>
      obtain ⟨a,b,c,d,e⟩ := hy
      refine ⟨a,hl.trans b,c,d,fun t ht hu hp => ?_⟩
      exact e t (le_of_not_ge (fun k => hx t ht k hp)) hu hp

private theorem lower_root {p v : Q3} {d l h : Rat} (hl : l ≤ h)
    (outside : d < (p.along v l).sq) (inside : (p.along v (closest p v l h)).sq ≤ d) :
    let u := -(p.dot v)/v.sq
    First (fun t => (p.real.along v.real t).sq ≤ (d:ℝ)) l h
      (some ⟨u,(d-(p.along v u).sq)/v.sq⟩) := by
  let u := -(p.dot v)/v.sq
  let x := closest p v l h
  let q := (d-(p.along v u).sq)/v.sq
  have ne : closest p v l h ≠ l := fun e => (not_le.mpr outside) (e ▸ inside)
  have hp : 0 < v.sq := by
    by_contra hv
    exact ne (if_neg hv)
  have hu : l < u := by
    by_contra! hu
    apply ne
    simp only [closest,if_pos hp]
    exact if_pos hu
  have hv : (0:ℝ) < v.real.sq := by simpa using (Rat.cast_pos (K:=ℝ)).mpr hp
  have hx : (x:ℝ) ≤ h := (closest_correct p v hl).2.1
  have he : p.real.dot v.real + (u:ℝ)*v.real.sq = 0 := by
    have z : p.dot v + u*v.sq = 0 := by
      dsimp [u]
      rw [div_mul_cancel₀ _ hp.ne',add_neg_cancel]
    simpa using congrArg (fun s : Rat => (s:ℝ)) z
  have hit (s : ℝ) : (p.real.along v.real s).sq ≤ (d:ℝ) ↔ (s-u)^2 ≤ (q:ℝ) := by
    have hqeq : (q:ℝ) = ((d:ℝ)-(p.real.along v.real u).sq)/v.real.sq := by
      simp only [q,Rat.cast_div,real_sq,Rat.cast_sub,real_along]
    rw [hqeq,le_div_iff₀ hv]
    have heq : (p.real.along v.real s).sq =
        (p.real.along v.real (u:ℝ)).sq + (s-u)^2*v.real.sq := by
      rw [sq_along,sq_along]
      linear_combination 2*(s-u)*he
    rw [heq]
    constructor <;> intro hh <;> linarith
  have hi := (hit x).mp (by simpa only [real_sq,real_along] using (Rat.cast_le (K:=ℝ)).mpr inside)
  have ho : (q:ℝ) < ((l:ℝ)-u)^2 := by
    apply lt_of_not_ge
    intro hy
    have hc := (hit l).mpr hy
    rw [← real_along,← real_sq,Rat.cast_le] at hc
    exact not_le.mpr outside hc
  have hq : (0:ℝ) ≤ q := (_root_.sq_nonneg _).trans hi
  have hs := Real.sq_sqrt hq
  have hn := Real.sqrt_nonneg (q:ℝ)
  have hlow (s : ℝ) (hc : (s-(u:ℝ))^2 ≤ (q:ℝ)) : (u:ℝ)-Real.sqrt q ≤ s := by
    by_contra! bad
    nlinarith
  refine ⟨Rat.cast_nonneg.mp hq,?_,(hlow _ hi).trans hx,(hit _).mpr ?_,?_⟩
  · have hul := Rat.cast_lt (K:=ℝ) |>.mpr hu
    change (l:ℝ) ≤ (u:ℝ)-Real.sqrt q
    by_contra! bad
    nlinarith
  · change ((u:ℝ)-Real.sqrt q-u)^2 ≤ (q:ℝ)
    nlinarith
  · exact fun s _ _ e => hlow s ((hit s).mp e)

theorem firstIn_exact (p v : Q3) (d : Rat) {lo hi : Rat} (h : lo ≤ hi) :
    First (fun t => (p.real.along v.real t).sq ≤ (d:ℝ)) lo hi (firstIn p v d lo hi) := by
  rw [firstIn]
  split
  next contact =>
    have he : (⟨lo,0⟩ : Surd).value = lo := by simp [Surd.value]
    simp only [First,he]
    exact ⟨le_rfl,le_rfl,Rat.cast_le.mpr h,by simpa using (Rat.cast_le (K:=ℝ)).mpr contact,
      fun _ hl _ _ => hl⟩
  next outside =>
    split
    next clear =>
      intro t hl hu hp
      have hm := (closest_correct p v h).2.2 t hl hu
      have hc := (Rat.cast_lt (K:=ℝ)).mpr clear
      rw [real_sq,real_along] at hc
      exact not_le.mpr hc (hm.trans hp)
    next hit => exact lower_root h (lt_of_not_ge outside) (le_of_not_gt hit)

theorem firstBall_exact (a b : State) (g : Q3) (ra rb dt : Rat) (hd : 0 ≤ dt) :
    First (fun t => ((a.flow g).path t).dist2 ((b.flow g).path t) ≤ ((ra:ℝ)+rb)^2)
      0 dt (firstBall a b ra rb dt) := by
  simpa only [firstBall,dist2,State.relative,Rat.cast_zero,Rat.cast_mul,Rat.cast_add,pow_two]
    using firstIn_exact (a.pos-b.pos) (a.vel-b.vel) ((ra+rb)*(ra+rb)) hd

namespace Guide
variable {a b : Guide} {g : Q3}

private theorem ordered_first (ha : a.valid g = true) (hb : b.valid g = true)
    (hab : a.event g ≤ b.event g) :
    First (fun s => a.gap b g s ≤ ((a.radius:ℝ)+b.radius)^2) 0 (b.event g)
      (a.orderedFirst b g) := by
  have h := Rat.cast_le (K:=ℝ) |>.mpr hab
  let d := (a.radius+b.radius)*(a.radius+b.radius)
  have hd : (d:ℝ) = ((a.radius:ℝ)+b.radius)^2 := by simp [d,pow_two]
  have first := firstIn_exact (a.start-b.start) (a.rate g-b.rate g) d (event_pos ha).le
  rw [Rat.cast_zero] at first
  have last := firstIn_exact (a.stop-b.start) (-(b.rate g)) d hab
  apply First.join (event_pos_real ha).le h
  · apply first.change
    intro t _ ht
    rw [hd,gap,center_left ha ht,center_left hb (ht.trans h),dist2,along_sub_along,real_sub,real_sub]
  · apply last.change
    intro t hl ht
    rw [hd,gap,center_right hl,center_left hb ht,dist2,sub_along,real_sub,real_neg]

theorem firstSq_exact (ha : a.valid g = true) (hb : b.valid g = true) :
    First (fun s => a.gap b g s ≤ ((a.radius:ℝ)+b.radius)^2) 0
      (max (a.event g:ℝ) (b.event g:ℝ)) (a.firstSq b g) := by
  rw [firstSq]
  split
  next h =>
    rw [max_eq_right (Rat.cast_le.mpr h)]
    exact ordered_first ha hb h
  next h =>
    rw [max_eq_left (Rat.cast_le.mpr (le_of_not_ge h))]
    apply (ordered_first hb ha (le_of_not_ge h)).change
    intro t _ _
    rw [gap,gap,dist2_symm,add_comm (b.radius:ℝ)]

theorem first_seconds (ha : a.valid g = true) (hb : b.valid g = true)
    {s : Surd} (hit : a.firstSq b g = some s) :
    let t := Real.sqrt s.value
    0 ≤ t ∧ (a.position g t).dist2 (b.position g t) ≤ ((a.radius:ℝ)+b.radius)^2 ∧
    ∀ u : ℝ, 0 ≤ u → (a.position g u).dist2 (b.position g u) ≤ ((a.radius:ℝ)+b.radius)^2 → t ≤ u := by
  have hx := firstSq_exact ha hb
  rw [hit] at hx
  obtain ⟨_,hl,hh,atS,first⟩ := hx
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩
  · rw [position,position,Real.sq_sqrt hl]; exact atS
  · intro u hu hc
    exact (Real.sqrt_le_iff).mpr ⟨hu,(le_total (u^2) (max (a.event g:ℝ) (b.event g:ℝ))).elim
      (fun h => first _ (_root_.sq_nonneg _) h hc) (fun h => hh.trans h)⟩
end Guide
end
end ProofMotion
