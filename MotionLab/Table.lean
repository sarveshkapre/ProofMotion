import MotionLab.Overlap
import ProofMotion.Bounce

/-!
Two coasting, smooth pucks in an axis-aligned rectangular arena. Position
is in metres, time in seconds. Only isolated impacts appear in this film.
The reference clock is an independent chain of common flights, while each
observed coordinate is supplied as its own list of cubic spans.
-/
namespace MotionLab.Table
open ProofMotion V3

structure Board where
  hx : Rat
  hy : Rat
  ra : Rat
  rb : Rat
  ma : Rat
  mb : Rat
  disc : Rat
  wall : Rat
  deriving Repr

def Board.valid (s : Board) : Bool :=
  decide (0 < s.ra ∧ 0 < s.rb ∧ 0 < s.ma ∧ 0 < s.mb ∧
    0 ≤ s.disc ∧ s.disc ≤ 1 ∧ 0 ≤ s.wall ∧ s.wall ≤ 1 ∧
    s.ra < s.hx ∧ s.rb < s.hx ∧ s.ra < s.hy ∧ s.rb < s.hy)

inductive Event
  | finish
  | collision
  | rail (second : Bool) (verticalComponent : Bool)
  deriving Repr,DecidableEq

structure Pair where
  a : State
  b : State
  deriving Repr,DecidableEq

def Pair.get (ab : Pair) (second : Bool) := if second then ab.b else ab.a

structure Leg where
  start : Rat
  dt : Rat
  initial : Pair
  endState : Pair
  event : Event
  deriving Repr

def Leg.stop (p : Leg) := p.start+p.dt
def Leg.inA (p : Leg) := p.initial.a.step 0 p.dt
def Leg.inB (p : Leg) := p.initial.b.step 0 p.dt
def Leg.pairImpact (p : Leg) (s : Board) : Impact :=
  ⟨p.inA.vel,p.inB.vel,s.ma,s.mb,p.inA.pos-p.inB.pos,s.disc⟩

def normalContact (halfRadius pos v e next : Rat) : Prop :=
  ((pos = halfRadius ∧ 0 < v) ∨ (pos = -halfRadius ∧ v < 0)) ∧
    0 ≤ e ∧ e ≤ 1 ∧ next = -e*v
instance (h x v e w : Rat) : Decidable (normalContact h x v e w) := by
  unfold normalContact
  infer_instance

theorem normal_passive {h x v e w : Rat} (ok : normalContact h x v e w) :
    w*v ≤ 0 ∧ w^2 ≤ v^2 := by
  obtain ⟨_,he,hm,rfl⟩ := ok
  constructor
  · rw [mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (mul_self_nonneg v)
  · rw [mul_pow,neg_sq]
    exact mul_le_of_le_one_left (_root_.sq_nonneg _) (by nlinarith)

def face (s : Board) (r : Rat) (axisY : Bool) (i : State) (v : Q3) : Bool :=
  if axisY then
    decide (normalContact (s.hy-r) i.pos.y i.vel.y s.wall v.y ∧ i.vel.x = v.x ∧ i.vel.z = v.z)
  else
    decide (normalContact (s.hx-r) i.pos.x i.vel.x s.wall v.x ∧ i.vel.y = v.y ∧ i.vel.z = v.z)

def Leg.response (p : Leg) (s : Board) : Bool :=
  let a := p.inA
  let b := p.inB
  let va := p.endState.a.vel
  let vb := p.endState.b.vel
  let c := p.pairImpact s
  let apart := (s.ra+s.rb)^2 < a.pos.dist2 b.pos
  let interior (r : Rat) (i : State) :=
    -(s.hx-r) < i.pos.x ∧ i.pos.x < s.hx-r ∧ -(s.hy-r) < i.pos.y ∧ i.pos.y < s.hy-r
  decide (p.endState.a.pos = a.pos ∧ p.endState.b.pos = b.pos) &&
  match p.event with
  | .finish =>
    decide (va = a.vel ∧ vb = b.vel ∧ apart ∧ interior s.ra a ∧ interior s.rb b)
  | .collision =>
    decide (bounce p.initial.a p.initial.b 0 s.ra s.rb s.ma s.mb s.disc p.dt = some c ∧
            va = c.outA ∧ vb = c.outB ∧ interior s.ra a ∧ interior s.rb b)
  | .rail second axisY =>
    let offCorner (r : Rat) (i : State) :=
      if axisY then -(s.hx-r) < i.pos.x ∧ i.pos.x < s.hx-r
      else -(s.hy-r) < i.pos.y ∧ i.pos.y < s.hy-r
    if second then
      decide (apart ∧ va = a.vel ∧ interior s.ra a ∧ offCorner s.rb b) && face s s.rb axisY b vb
    else
      decide (apart ∧ vb = b.vel ∧ interior s.rb b ∧ offCorner s.ra a) && face s s.ra axisY a va

def inside (s : Board) (r : Rat) (a : State) (dt : Rat) : Bool :=
  let x := a.axisLaw 0 .x
  let y := a.axisLaw 0 .y
  let zero : AxisLaw := ⟨0,0,0⟩
  decide (a.pos.z = 0 ∧ a.vel.z = 0 ∧
    Affine.close x zero (s.hx-r) 0 ∧ Affine.close x zero (s.hx-r) dt ∧
    Affine.close y zero (s.hy-r) 0 ∧ Affine.close y zero (s.hy-r) dt)

def OnTable (s : Board) (r : Rat) (a : State) (u : ℝ) : Prop :=
  |((a.flow 0).path u).x| ≤ ((s.hx-r:Rat):ℝ) ∧
  |((a.flow 0).path u).y| ≤ ((s.hy-r:Rat):ℝ) ∧
  ((a.flow 0).path u).z = 0

theorem on_table {s : Board} {r : Rat} {a : State} {dt : Rat}
    (h : inside s r a dt = true) (u : ℝ) (l : 0 ≤ u) (m : u ≤ dt) : OnTable s r a u := by
  simp only [inside,decide_eq_true_eq] at h
  obtain ⟨z,v,hx,kx,hy,ky⟩ := h
  have h0 : ((0:Rat):ℝ) ≤ u := by simpa
  have xx := Affine.between (a:=a.axisLaw 0 .x) (b:=⟨0,0,0⟩) rfl rfl hx kx u h0 m
  have yy := Affine.between (a:=a.axisLaw 0 .y) (b:=⟨0,0,0⟩) rfl rfl hy ky u h0 m
  have zero : (AxisLaw.mk 0 0 0).position u = 0 := by simp [AxisLaw.position]
  rw [zero,sub_zero,State.axisLaw_exact] at xx yy
  exact ⟨xx,yy,by simp [State.flow,Flow.path,V3.along,V3.real,z,v]⟩

def Leg.clear (p : Leg) (s : Board) : Bool :=
  let u := driftClosest p.initial.a p.initial.b p.dt
  decide (0 < p.dt ∧ (s.ra+s.rb)^2 ≤
    (p.initial.a.step 0 u).pos.dist2 (p.initial.b.step 0 u).pos) &&
    inside s s.ra p.initial.a p.dt && inside s s.rb p.initial.b p.dt

def Leg.Safe (p : Leg) (s : Board) : Prop :=
  0 < p.dt ∧ ∀ u : ℝ, 0 ≤ u → u ≤ p.dt →
    OnTable s s.ra p.initial.a u ∧ OnTable s s.rb p.initial.b u ∧
    ((s.ra:ℝ)+s.rb)^2 ≤ ((p.initial.a.flow 0).path u).dist2 ((p.initial.b.flow 0).path u)

theorem Leg.safe {p : Leg} {s : Board} (ok : p.clear s = true) : p.Safe s := by
  simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hd,hg⟩,a⟩,b⟩ := ok
  refine ⟨hd,?_⟩
  intro u lo hi
  refine ⟨on_table a u lo hi,on_table b u lo hi,?_⟩
  have h := (State.drift_minimum p.initial.a p.initial.b 0 hd.le).2.2 u lo hi
  apply le_trans _ h
  simpa only [Rat.cast_pow,Rat.cast_add,real_dist2] using (Rat.cast_le (K:=ℝ)).mpr hg

def follows (s : Board) : List Leg → Rat → Rat → Pair → Bool
  | [],_,_,_ => false
  | p::ps,start,stop,initial =>
      (decide (p.start = start ∧ p.initial = initial) && p.clear s && p.response s) &&
      if ps.isEmpty then decide (p.stop = stop ∧ p.event = .finish)
      else decide (p.event ≠ .finish) && follows s ps p.stop stop p.endState

theorem coherent {s : Board} {ps : List Leg} {start stop : Rat} {initial : Pair}
    (ok : follows s ps start stop initial = true) :
    (∀ p ∈ ps, p.Safe s ∧ p.response s = true) ∧
    ∀ t : ℝ, (start:ℝ) ≤ t → t ≤ stop → ∃ p ∈ ps, (p.start:ℝ) ≤ t ∧ t ≤ p.stop := by
  induction ps generalizing start initial with
  | nil => simp [follows] at ok
  | cons p ps ih =>
    simp only [follows,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,hp⟩,hr⟩,h⟩ := ok
    have one := And.intro (Leg.safe hp) hr
    by_cases e : ps.isEmpty = true
    · rw [if_pos e,decide_eq_true_eq] at h
      have ep : ps = [] := List.isEmpty_iff.mp e
      rw [ep,← h.1]
      exact ⟨by simpa using one,fun t l r => ⟨p,by simp,l,r⟩⟩
    · rw [if_neg e,Bool.and_eq_true] at h
      obtain ⟨leg,total⟩ := ih h.2
      refine ⟨List.forall_mem_cons.mpr ⟨one,leg⟩,?_⟩
      intro t l r
      rcases le_total t (p.stop:ℝ) with h|h
      · exact ⟨p,by simp,l,h⟩
      obtain ⟨q,mem,lo,hi⟩ := total t h r
      exact ⟨q,List.mem_cons_of_mem _ mem,lo,hi⟩

def Leg.law (p : Leg) (second : Bool) (k : Axis) : AxisLaw :=
  (p.initial.get second).axisLaw 0 k

def matchesAll (source : List Span) (ref : List Leg) (second : Bool) (k : Axis)
    (endTime eps : Rat) : Bool :=
  Span.covers source 0 endTime &&
  ref.all (fun p => source.all (fun q => q.agrees (p.law second k) p.start p.stop eps))

def Tracks (source : List Span) (ref : List Leg) (second : Bool) (k : Axis)
    (endTime eps : Rat) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ endTime →
    (∃ p ∈ ref, (p.start:ℝ) ≤ t ∧ t ≤ p.stop) ∧
    (∃ q ∈ source, (q.start:ℝ) ≤ t ∧ t ≤ q.stop) ∧
    ∀ p ∈ ref, (p.start:ℝ) ≤ t → t ≤ p.stop →
    ∀ q ∈ source, (q.start:ℝ) ≤ t → t ≤ q.stop →
      |q.sample t - (((p.initial.get second).flow 0).path (t-p.start)).coord k| ≤ (eps:ℝ)

/-- Every real time, including the slivers between the submitted event
times and the independently derived ones. Either side of a key is covered. -/
theorem tracks {source : List Span} {ref : List Leg} {second : Bool} {k : Axis}
    {endTime eps : Rat} {s : Board} {initial : Pair}
    (h : follows s ref 0 endTime initial = true)
    (ok : matchesAll source ref second k endTime eps = true) :
    Tracks source ref second k endTime eps := by
  simp only [matchesAll,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨valid,total⟩ := Span.coverage ok.1
  intro t lo hi
  have lo' : ((0:Rat):ℝ) ≤ t := by simpa
  refine ⟨(coherent h).2 t lo' hi,total t lo' hi,?_⟩
  intro p hp l r q hq a b
  have ha : (p.law second k).accel = 0 := by cases k <;> rfl
  have hh := Span.overlap (valid q hq) ha (ok.2 p hp q hq) t a b l r
  rw [Leg.law,State.axisLaw_exact] at hh
  exact hh
end MotionLab.Table
