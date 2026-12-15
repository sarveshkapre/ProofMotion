import MotionLab.Table
open ProofMotion MotionLab MotionLab.Table
namespace BankShot
set_option maxHeartbeats 65000000
set_option maxRecDepth 20000
def board : Board := ⟨(2/1 : Rat),(3/2 : Rat),(1/5 : Rat),(1/5 : Rat),(1/5 : Rat),(3/10 : Rat),(9/10 : Rat),(23/25 : Rat)⟩
def first : Pair := ⟨⟨⟨(-38/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩⟩
def duration : Rat := (2/1 : Rat)
def accuracy : Rat := (1/100000000000 : Rat)
def m0 : Leg := ⟨(0/1 : Rat),(2/5 : Rat),⟨⟨⟨(-38/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩⟩,⟨⟨⟨(-8/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩⟩,.collision⟩
def m1 : Leg := ⟨(2/5 : Rat),(1475/2052 : Rat),⟨⟨⟨(-8/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩⟩,⟨⟨⟨(4499/17100 : Rat),(13/10 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(236/225 : Rat),(-68/75 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩⟩,.rail false true⟩
def m2 : Leg := ⟨(11479/10260 : Rat),(1475/4104 : Rat),⟨⟨⟨(4499/17100 : Rat),(13/10 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(236/225 : Rat),(-68/75 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩⟩,⟨⟨⟨(6323/11400 : Rat),(1893/2500 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(118/75 : Rat),(-13/10 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩⟩,.rail true true⟩
def m3 : Leg := ⟨(10111/6840 : Rat),(425/2736 : Rat),⟨⟨⟨(6323/11400 : Rat),(1893/2500 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(118/75 : Rat),(-13/10 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩⟩,⟨⟨⟨(5173/7600 : Rat),(2613/5000 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(9/5 : Rat),(-2859/2500 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩⟩,.rail true false⟩
def m4 : Leg := ⟨(2483/1520 : Rat),(557/1520 : Rat),⟨⟨⟨(5173/7600 : Rat),(2613/5000 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(9/5 : Rat),(-2859/2500 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩⟩,⟨⟨⟨(3056/3125 : Rat),(-2409/78125 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩,⟨⟨(102192/78125 : Rat),(-60519/78125 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩⟩,.finish⟩
def reference : List Leg := [m0,m1,m2,m3,m4]
theorem parameters : board.valid = true := by decide +kernel
theorem history : follows board reference 0 duration first = true := by decide +kernel
theorem safe : ∀ p ∈ reference, p.Safe board ∧ p.response board = true := (coherent history).1
def c := m0.pairImpact board
theorem collision : BounceSpec first.a first.b 0 board.ra board.rb board.ma board.mb board.disc m0.dt c := bounce_spec (by decide +kernel)
theorem momentum : V3.scale c.massA c.outA + V3.scale c.massB c.outB =
    V3.scale c.massA c.va + V3.scale c.massB c.vb := Impact.momentum collision.constraints
theorem energy : c.kinetic c.outA c.outB ≤ c.kinetic c.va c.vb := Impact.passive collision.constraints
theorem first_hit : ∀ t : ℝ, t < m0.dt → ((board.ra:ℝ)+board.rb)^2 <
    ((first.a.flow 0).path t).dist2 ((first.b.flow 0).path t) := collision.first_contact
def joined : List Span → Bool
  | [] => true
  | [_] => true
  | p::q::rest => decide (p.curve.d.pos = q.curve.a.pos) && joined (q::rest)
def red_x : List Span := [⟨(0/1 : Rat),(2/5 : Rat),⟨⟨(0/1 : Rat),(-38/25 : Rat)⟩,⟨(2/15 : Rat),(-28/25 : Rat)⟩,⟨(4/15 : Rat),(-18/25 : Rat)⟩,⟨(2/5 : Rat),(-8/25 : Rat)⟩⟩⟩,⟨(2/5 : Rat),(55940545809/50000000000 : Rat),⟨⟨(0/1 : Rat),(-8/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(-12563352827/100000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(6873294347/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(328874269/1250000000 : Rat)⟩⟩⟩,⟨(55940545809/50000000000 : Rat),(2/1 : Rat),⟨⟨(0/1 : Rat),(328874269/1250000000 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(50137294347/100000000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(73964647173/100000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(3056/3125 : Rat)⟩⟩⟩]
theorem key_red_x : joined red_x = true := by decide +kernel
theorem fit_red_x : Tracks red_x reference false .x duration accuracy :=
  tracks history (by decide +kernel)
def red_y : List Span := [⟨(0/1 : Rat),(2/5 : Rat),⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(2/15 : Rat),(3/25 : Rat)⟩,⟨(4/15 : Rat),(3/25 : Rat)⟩,⟨(2/5 : Rat),(3/25 : Rat)⟩⟩⟩,⟨(2/5 : Rat),(55940545809/50000000000 : Rat),⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(51333333333/100000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(90666666667/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(13/10 : Rat)⟩⟩⟩,⟨(55940545809/50000000000 : Rat),(2/1 : Rat),⟨⟨(0/1 : Rat),(13/10 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(85638826667/100000000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(41277653333/100000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(-2409/78125 : Rat)⟩⟩⟩]
theorem key_red_y : joined red_y = true := by decide +kernel
theorem fit_red_y : Tracks red_y reference false .y duration accuracy :=
  tracks history (by decide +kernel)
def ivory_x : List Span := [⟨(0/1 : Rat),(2/5 : Rat),⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(2/15 : Rat),(0/1 : Rat)⟩,⟨(4/15 : Rat),(0/1 : Rat)⟩,⟨(2/5 : Rat),(0/1 : Rat)⟩⟩⟩,⟨(2/5 : Rat),(147821637427/100000000000 : Rat),⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(13111111111/25000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(104888888889/100000000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(157333333333/100000000000 : Rat)⟩⟩⟩,⟨(147821637427/100000000000 : Rat),(81677631579/50000000000 : Rat),⟨⟨(0/1 : Rat),(157333333333/100000000000 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(164888888889/100000000000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(43111111111/25000000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(9/5 : Rat)⟩⟩⟩,⟨(81677631579/50000000000 : Rat),(2/1 : Rat),⟨⟨(0/1 : Rat),(9/5 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(127814/78125 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(115003/78125 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(102192/78125 : Rat)⟩⟩⟩]
theorem key_ivory_x : joined ivory_x = true := by decide +kernel
theorem fit_ivory_x : Tracks ivory_x reference true .x duration accuracy :=
  tracks history (by decide +kernel)
def ivory_y : List Span := [⟨(0/1 : Rat),(2/5 : Rat),⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(2/15 : Rat),(-3/25 : Rat)⟩,⟨(4/15 : Rat),(-3/25 : Rat)⟩,⟨(2/5 : Rat),(-3/25 : Rat)⟩⟩⟩,⟨(2/5 : Rat),(147821637427/100000000000 : Rat),⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(-51333333333/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(-90666666667/100000000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(-13/10 : Rat)⟩⟩⟩,⟨(147821637427/100000000000 : Rat),(81677631579/50000000000 : Rat),⟨⟨(0/1 : Rat),(-13/10 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(-124786666667/100000000000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(-119573333333/100000000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(-2859/2500 : Rat)⟩⟩⟩,⟨(81677631579/50000000000 : Rat),(2/1 : Rat),⟨⟨(0/1 : Rat),(-2859/2500 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(-159471/156250 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(-280509/312500 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(-60519/78125 : Rat)⟩⟩⟩]
theorem key_ivory_y : joined ivory_y = true := by decide +kernel
theorem fit_ivory_y : Tracks ivory_y reference true .y duration accuracy :=
  tracks history (by decide +kernel)
#print axioms parameters
#print axioms history
#print axioms safe
#print axioms collision
#print axioms momentum
#print axioms energy
#print axioms first_hit
#print axioms key_red_x
#print axioms fit_red_x
#print axioms key_red_y
#print axioms fit_red_y
#print axioms key_ivory_x
#print axioms fit_ivory_x
#print axioms key_ivory_y
#print axioms fit_ivory_y
end BankShot
