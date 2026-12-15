import ProofMotion
namespace ProofMotion.Takes_fall_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(33892/15625 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (16/25 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(-3924/625 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (8312013/390625 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_0
namespace ProofMotion.Takes_fall_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(2943/625 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (12/25 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(20158/15625 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (9887499/781250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_1
namespace ProofMotion.Takes_fall_2
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(20158/15625 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (12/25 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(-2943/625 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (9887499/781250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_2
namespace ProofMotion.Takes_fall_3
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(8829/2500 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (9/25 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(99461/125000 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (97571241/12500000 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_3
namespace ProofMotion.Takes_fall_4
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(99461/125000 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (9/25 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(-8829/2500 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (97571241/12500000 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_4
namespace ProofMotion.Takes_fall_5
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(4/25 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(26487/10000 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def time : Rat := (27/100 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(0/1 : Rat),(1035149/2000000 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (1015481169/200000000 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_fall_5
namespace ProofMotion.Takes_before_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(33892/15625 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (16/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(4548907/2097152 : Rat)⟩,⟨(11184811/52428800 : Rat),(4548907/2097152 : Rat)⟩,⟨(1118481/2621440 : Rat),(5368709/33554432 : Rat)⟩,⟨(16/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(33892/15625 : Rat)⟩,⟨(16/75 : Rat),(33892/15625 : Rat)⟩,⟨(32/75 : Rat),(23428/15625 : Rat)⟩,⟨(16/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (138063490058026681/171798691840000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (5368709/16777216 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (78151221/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-17672127781976137091/35184372088832000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_0
namespace ProofMotion.Takes_before_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(2943/625 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (12/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(4/25 : Rat),(5368709/33554432 : Rat)⟩,⟨(8/25 : Rat),(2705561/2097152 : Rat)⟩,⟨(12/25 : Rat),(2705561/2097152 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(4/25 : Rat),(14272/15625 : Rat)⟩,⟨(8/25 : Rat),(20158/15625 : Rat)⟩,⟨(12/25 : Rat),(20158/15625 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (296252079567/655360000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (6/25 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (48657685/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-296252072259/1048576000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_1
namespace ProofMotion.Takes_before_2
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(20158/15625 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (12/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(2705561/2097152 : Rat)⟩,⟨(4/25 : Rat),(2705561/2097152 : Rat)⟩,⟨(8/25 : Rat),(5368709/33554432 : Rat)⟩,⟨(12/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(20158/15625 : Rat)⟩,⟨(4/25 : Rat),(20158/15625 : Rat)⟩,⟨(8/25 : Rat),(14272/15625 : Rat)⟩,⟨(12/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (296252079567/655360000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (6/25 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (48657685/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-296252072259/1048576000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_2
namespace ProofMotion.Takes_before_3
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(8829/2500 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (9/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(3/25 : Rat),(5368709/33554432 : Rat)⟩,⟨(6/25 : Rat),(13349429/16777216 : Rat)⟩,⟨(9/25 : Rat),(13349429/16777216 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(3/25 : Rat),(36487/62500 : Rat)⟩,⟨(6/25 : Rat),(99461/125000 : Rat)⟩,⟨(9/25 : Rat),(99461/125000 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (333283600841/1310720000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (9/50 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (32067567/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-166641810841/1048576000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_3
namespace ProofMotion.Takes_before_4
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(99461/125000 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (9/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(13349429/16777216 : Rat)⟩,⟨(3/25 : Rat),(13349429/16777216 : Rat)⟩,⟨(6/25 : Rat),(5368709/33554432 : Rat)⟩,⟨(9/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(99461/125000 : Rat)⟩,⟨(3/25 : Rat),(99461/125000 : Rat)⟩,⟨(6/25 : Rat),(36487/62500 : Rat)⟩,⟨(9/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (333283600841/1310720000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (9/50 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (32067567/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-166641810841/1048576000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_4
namespace ProofMotion.Takes_before_5
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(26487/10000 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (27/100 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(9/100 : Rat),(5368709/33554432 : Rat)⟩,⟨(9/50 : Rat),(8683459/16777216 : Rat)⟩,⟨(27/100 : Rat),(8683459/16777216 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(9/100 : Rat),(398383/1000000 : Rat)⟩,⟨(9/50 : Rat),(1035149/2000000 : Rat)⟩,⟨(27/100 : Rat),(1035149/2000000 : Rat)⟩⟩
def result : Cubic.Result := .violated (1/2 : Rat)

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (187472026059/1310720000000 : Rat) ∧ shape.assess law tol = result ∧ (shape.sample (1/2 : Rat)).time = (27/200 : Rat) ∧ (shape.sample (1/2 : Rat)).pos = (22735627/67108864 : Rat) ∧ shape.error law (1/2 : Rat) = (-93736017309/1048576000000 : Rat) := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2.1]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_before_5
namespace ProofMotion.Takes_horizon_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def left : State := ⟨⟨(-38/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def right : State := ⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def g : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def h : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def ra : Rat := (1/5 : Rat)
def rb : Rat := (1/5 : Rat)
def dt : Rat := (2/1 : Rat)
def depth : Nat := 0
def result : Verdict := .contact (19/75 : Rat)

theorem checked : 0 < dt ∧ Arc.balls left right g h ra rb dt depth = result ∧ g = h ∧ firstBall left right ra rb dt = some ⟨(38/75 : Rat),(64/5625 : Rat)⟩ ∧ (19/75 : Rat)*dt = (38/75 : Rat) := by decide +kernel
theorem continuous : Arc.BallsSound left right g h ra rb dt result := by
  rw [← checked.2.1]
  exact Arc.balls_sound _ _ _ _ _ _ _ checked.1 _
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_horizon_0
namespace ProofMotion.Takes_table_0_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(-38/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (2/5 : Rat)
def after : State := ⟨⟨(-8/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (9/2 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_0_0
namespace ProofMotion.Takes_table_0_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (2/5 : Rat)
def after : State := ⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (0/1 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_0_1
namespace ProofMotion.Takes_pair_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def left : State := ⟨⟨(-38/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(3/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def right : State := ⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def ra : Rat := (1/5 : Rat)
def rb : Rat := (1/5 : Rat)
def time : Rat := (2/5 : Rat)
def impact : Impact := ⟨(left.step field time).vel,(right.step field time).vel,(1/5 : Rat),(3/10 : Rat),⟨(-8/25 : Rat),(6/25 : Rat),(0/1 : Rat)⟩,(9/10 : Rat)⟩

theorem checked : bounce left right field ra rb (1/5 : Rat) (3/10 : Rat) (9/10 : Rat) time = some impact ∧
    impact.outA = ⟨(507/625 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩ ∧ impact.outB = ⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩ ∧
    impact.impulse = ⟨(-1368/3125 : Rat),(1026/3125 : Rat),(0/1 : Rat)⟩ ∧ impact.normal = ⟨(-8/25 : Rat),(6/25 : Rat),(0/1 : Rat)⟩ ∧
    impact.kinetic impact.va impact.vb = (9/10 : Rat) ∧
    impact.kinetic impact.outA impact.outB = (26073/31250 : Rat) ∧
    impact.lost = (1026/15625 : Rat) := by decide +kernel
theorem continuous : BounceSpec left right field ra rb (1/5 : Rat) (3/10 : Rat) (9/10 : Rat) time impact := bounce_spec checked.1
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_pair_0
namespace ProofMotion.Takes_table_1_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(-8/25 : Rat),(3/25 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (1475/2052 : Rat)
def after : State := ⟨⟨(4499/17100 : Rat),(13/10 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (52389/31250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_1_0
namespace ProofMotion.Takes_table_1_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(0/1 : Rat),(-3/25 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (1475/2052 : Rat)
def after : State := ⟨⟨(236/225 : Rat),(-68/75 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (25992/15625 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_1_1
namespace ProofMotion.Takes_horizon_2
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def left : State := ⟨⟨(4499/17100 : Rat),(13/10 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def right : State := ⟨⟨(236/225 : Rat),(-68/75 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩
def g : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def h : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def ra : Rat := (1/5 : Rat)
def rb : Rat := (1/5 : Rat)
def dt : Rat := (9041/10260 : Rat)
def depth : Nat := 0
def result : Verdict := .clear

theorem checked : 0 < dt ∧ Arc.balls left right g h ra rb dt depth = result ∧ g = h ∧ firstBall left right ra rb dt = none := by decide +kernel
theorem continuous : Arc.BallsSound left right g h ra rb dt result := by
  rw [← checked.2.1]
  exact Arc.balls_sound _ _ _ _ _ _ _ checked.1 _
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_horizon_2
namespace ProofMotion.Takes_table_2_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(4499/17100 : Rat),(13/10 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (1475/4104 : Rat)
def after : State := ⟨⟨(6323/11400 : Rat),(1893/2500 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (717521229/488281250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_2_0
namespace ProofMotion.Takes_table_2_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(236/225 : Rat),(-68/75 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (1475/4104 : Rat)
def after : State := ⟨⟨(118/75 : Rat),(-13/10 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (25992/15625 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_2_1
namespace ProofMotion.Takes_horizon_3
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def left : State := ⟨⟨(6323/11400 : Rat),(1893/2500 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def right : State := ⟨⟨(118/75 : Rat),(-13/10 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩
def g : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def h : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def ra : Rat := (1/5 : Rat)
def rb : Rat := (1/5 : Rat)
def dt : Rat := (3569/6840 : Rat)
def depth : Nat := 0
def result : Verdict := .clear

theorem checked : 0 < dt ∧ Arc.balls left right g h ra rb dt depth = result ∧ g = h ∧ firstBall left right ra rb dt = none := by decide +kernel
theorem continuous : Arc.BallsSound left right g h ra rb dt result := by
  rw [← checked.2.1]
  exact Arc.balls_sound _ _ _ _ _ _ _ checked.1 _
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_horizon_3
namespace ProofMotion.Takes_table_3_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(6323/11400 : Rat),(1893/2500 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (425/2736 : Rat)
def after : State := ⟨⟨(5173/7600 : Rat),(2613/5000 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (717521229/488281250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_3_0
namespace ProofMotion.Takes_table_3_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(118/75 : Rat),(-13/10 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (425/2736 : Rat)
def after : State := ⟨⟨(9/5 : Rat),(-2859/2500 : Rat),(0/1 : Rat)⟩,⟨(912/625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (383667912/244140625 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_3_1
namespace ProofMotion.Takes_horizon_4
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def left : State := ⟨⟨(5173/7600 : Rat),(2613/5000 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def right : State := ⟨⟨(9/5 : Rat),(-2859/2500 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩
def g : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def h : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def ra : Rat := (1/5 : Rat)
def rb : Rat := (1/5 : Rat)
def dt : Rat := (557/1520 : Rat)
def depth : Nat := 0
def result : Verdict := .clear

theorem checked : 0 < dt ∧ Arc.balls left right g h ra rb dt depth = result ∧ g = h ∧ firstBall left right ra rb dt = none := by decide +kernel
theorem continuous : Arc.BallsSound left right g h ra rb dt result := by
  rw [← checked.2.1]
  exact Arc.balls_sound _ _ _ _ _ _ _ checked.1 _
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_horizon_4
namespace ProofMotion.Takes_table_4_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(5173/7600 : Rat),(2613/5000 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (557/1520 : Rat)
def after : State := ⟨⟨(3056/3125 : Rat),(-2409/78125 : Rat),(0/1 : Rat)⟩,⟨(507/625 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (717521229/488281250 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_4_0
namespace ProofMotion.Takes_table_4_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def body : State := ⟨⟨(9/5 : Rat),(-2859/2500 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩
def field : Q3 := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def time : Rat := (557/1520 : Rat)
def after : State := ⟨⟨(102192/78125 : Rat),(-60519/78125 : Rat),(0/1 : Rat)⟩,⟨(-20976/15625 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩⟩

theorem checked : body.step field time = after ∧ after.energy field = (13749768/9765625 : Rat) := by decide +kernel
theorem continuous : after.pos.real = (body.flow field).path time ∧
    after.vel.real = (body.flow field).speed time := by
  rw [← checked.1]
  exact State.step_exact ..
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_table_4_1
namespace ProofMotion.Takes_red_0_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-38/25 : Rat),(3/1 : Rat),(0/1 : Rat)⟩
def dt : Rat := (2/5 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-38/25 : Rat)⟩,⟨(2/15 : Rat),(-28/25 : Rat)⟩,⟨(4/15 : Rat),(-18/25 : Rat)⟩,⟨(2/5 : Rat),(-8/25 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-38/25 : Rat)⟩,⟨(2/15 : Rat),(-28/25 : Rat)⟩,⟨(4/15 : Rat),(-18/25 : Rat)⟩,⟨(2/5 : Rat),(-8/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (0/1 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_0_0
namespace ProofMotion.Takes_red_0_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(3/25 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def dt : Rat := (2/5 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(2/15 : Rat),(3/25 : Rat)⟩,⟨(4/15 : Rat),(3/25 : Rat)⟩,⟨(2/5 : Rat),(3/25 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(2/15 : Rat),(3/25 : Rat)⟩,⟨(4/15 : Rat),(3/25 : Rat)⟩,⟨(2/5 : Rat),(3/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (0/1 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_0_1
namespace ProofMotion.Takes_red_1_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-8/25 : Rat),(507/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (35940545809/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-8/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(-12563352827/100000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(6873294347/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(328874269/1250000000 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-8/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(-3926047758279/31250000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(1073952241721/15625000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(8221856725163/31250000000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (163/31250000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_1_0
namespace ProofMotion.Takes_red_1_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(3/25 : Rat),(1026/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (35940545809/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(51333333333/100000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(90666666667/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(13/10 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(3/25 : Rat)⟩,⟨(35940545809/150000000000 : Rat),(8020833333339/15625000000000 : Rat)⟩,⟨(35940545809/75000000000 : Rat),(7083333333339/7812500000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(20312500000017/15625000000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (231/125000000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_1_1
namespace ProofMotion.Takes_red_2_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(8221856725163/31250000000000 : Rat),(507/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (44059454191/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(328874269/1250000000 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(50137294347/100000000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(73964647173/100000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(3056/3125 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(8221856725163/31250000000000 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(7833952241721/15625000000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(23113952241721/31250000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(3056/3125 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (163/31250000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_2_0
namespace ProofMotion.Takes_red_2_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(507812499999609/390625000000000 : Rat),(-23598/15625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (44059454191/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(13/10 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(85638826667/100000000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(41277653333/100000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(-2409/78125 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(507812499999609/390625000000000 : Rat)⟩,⟨(44059454191/150000000000 : Rat),(167263333333203/195312500000000 : Rat)⟩,⟨(44059454191/75000000000 : Rat),(161240833333203/390625000000000 : Rat)⟩,⟨(44059454191/50000000000 : Rat),(-2409/78125 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (1563/625000000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_red_2_1
namespace ProofMotion.Takes_ivory_0_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(0/1 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def dt : Rat := (2/5 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(2/15 : Rat),(0/1 : Rat)⟩,⟨(4/15 : Rat),(0/1 : Rat)⟩,⟨(2/5 : Rat),(0/1 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(2/15 : Rat),(0/1 : Rat)⟩,⟨(4/15 : Rat),(0/1 : Rat)⟩,⟨(2/5 : Rat),(0/1 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (0/1 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_0_0
namespace ProofMotion.Takes_ivory_0_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-3/25 : Rat),(0/1 : Rat),(0/1 : Rat)⟩
def dt : Rat := (2/5 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(2/15 : Rat),(-3/25 : Rat)⟩,⟨(4/15 : Rat),(-3/25 : Rat)⟩,⟨(2/5 : Rat),(-3/25 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(2/15 : Rat),(-3/25 : Rat)⟩,⟨(4/15 : Rat),(-3/25 : Rat)⟩,⟨(2/5 : Rat),(-3/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (0/1 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_0_1
namespace ProofMotion.Takes_ivory_1_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(0/1 : Rat),(912/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (107821637427/100000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(13111111111/25000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(104888888889/100000000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(157333333333/100000000000 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(0/1 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(2048611111113/3906250000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(2048611111113/1953125000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(6145833333339/3906250000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (299/62500000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_1_0
namespace ProofMotion.Takes_ivory_1_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-3/25 : Rat),(-684/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (107821637427/100000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(-51333333333/100000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(-90666666667/100000000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(-13/10 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-3/25 : Rat)⟩,⟨(35940545809/100000000000 : Rat),(-8020833333339/15625000000000 : Rat)⟩,⟨(35940545809/50000000000 : Rat),(-7083333333339/7812500000000 : Rat)⟩,⟨(107821637427/100000000000 : Rat),(-20312500000017/15625000000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (231/125000000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_1_1
namespace ProofMotion.Takes_ivory_2_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(6145833333339/3906250000000 : Rat),(912/625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (15533625731/100000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(157333333333/100000000000 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(164888888889/100000000000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(43111111111/25000000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(9/5 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(6145833333339/3906250000000 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(1610243055557/976562500000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(6736111111117/3906250000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(3515625000003/1953125000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (299/62500000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_2_0
namespace ProofMotion.Takes_ivory_2_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-507812499999609/390625000000000 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (15533625731/100000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-13/10 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(-124786666667/100000000000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(-119573333333/100000000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(-2859/2500 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-507812499999609/390625000000000 : Rat)⟩,⟨(15533625731/300000000000 : Rat),(-121861979166567/97656250000000 : Rat)⟩,⟨(15533625731/150000000000 : Rat),(-467083333332927/390625000000000 : Rat)⟩,⟨(15533625731/100000000000 : Rat),(-223359374999793/195312500000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (8367/3125000000000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_2_1
namespace ProofMotion.Takes_ivory_3_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(87890624999931/48828125000000 : Rat),(-20976/15625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (18322368421/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(9/5 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(127814/78125 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(115003/78125 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(102192/78125 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(87890624999931/48828125000000 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(39941874999977/24414062500000 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(71876874999977/48828125000000 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(102192/78125 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (69/48828125000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_3_0
namespace ProofMotion.Takes_ivory_3_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(-223359374999793/195312500000000 : Rat),(15732/15625 : Rat),(0/1 : Rat)⟩
def dt : Rat := (18322368421/50000000000 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(-2859/2500 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(-159471/156250 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(-280509/312500 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(-60519/78125 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(-223359374999793/195312500000000 : Rat)⟩,⟨(18322368421/150000000000 : Rat),(-99669374999931/97656250000000 : Rat)⟩,⟨(18322368421/75000000000 : Rat),(-175318124999931/195312500000000 : Rat)⟩,⟨(18322368421/50000000000 : Rat),(-60519/78125 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (207/195312500000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_ivory_3_1
namespace ProofMotion.Takes_after_0
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(33892/15625 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (16/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(4548907/2097152 : Rat)⟩,⟨(11184811/52428800 : Rat),(4548907/2097152 : Rat)⟩,⟨(11184811/26214400 : Rat),(3144453/2097152 : Rat)⟩,⟨(16/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(33892/15625 : Rat)⟩,⟨(16/75 : Rat),(33892/15625 : Rat)⟩,⟨(32/75 : Rat),(23428/15625 : Rat)⟩,⟨(16/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (3709/32768000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_0
namespace ProofMotion.Takes_after_1
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(2943/625 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (12/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(4/25 : Rat),(15324443/16777216 : Rat)⟩,⟨(8/25 : Rat),(2705561/2097152 : Rat)⟩,⟨(12/25 : Rat),(2705561/2097152 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(4/25 : Rat),(14272/15625 : Rat)⟩,⟨(8/25 : Rat),(20158/15625 : Rat)⟩,⟨(12/25 : Rat),(20158/15625 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (609/32768000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_1
namespace ProofMotion.Takes_after_2
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(20158/15625 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (12/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(2705561/2097152 : Rat)⟩,⟨(4/25 : Rat),(2705561/2097152 : Rat)⟩,⟨(8/25 : Rat),(15324443/16777216 : Rat)⟩,⟨(12/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(20158/15625 : Rat)⟩,⟨(4/25 : Rat),(20158/15625 : Rat)⟩,⟨(8/25 : Rat),(14272/15625 : Rat)⟩,⟨(12/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (609/32768000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_2
namespace ProofMotion.Takes_after_3
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(8829/2500 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (9/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(3/25 : Rat),(2448601/4194304 : Rat)⟩,⟨(6/25 : Rat),(13349429/16777216 : Rat)⟩,⟨(9/25 : Rat),(13349429/16777216 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(3/25 : Rat),(36487/62500 : Rat)⟩,⟨(6/25 : Rat),(99461/125000 : Rat)⟩,⟨(9/25 : Rat),(99461/125000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (4417/163840000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_3
namespace ProofMotion.Takes_after_4
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(99461/125000 : Rat),(0/1 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (9/25 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(13349429/16777216 : Rat)⟩,⟨(3/25 : Rat),(13349429/16777216 : Rat)⟩,⟨(6/25 : Rat),(2448601/4194304 : Rat)⟩,⟨(9/25 : Rat),(5368709/33554432 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(99461/125000 : Rat)⟩,⟨(3/25 : Rat),(99461/125000 : Rat)⟩,⟨(6/25 : Rat),(36487/62500 : Rat)⟩,⟨(9/25 : Rat),(4/25 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (4417/163840000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_4
namespace ProofMotion.Takes_after_5
open V3
set_option maxHeartbeats 64000000
set_option maxRecDepth 50000
set_option synthInstance.maxSize 4096
def law : AxisLaw := ⟨(4/25 : Rat),(26487/10000 : Rat),(-981/100 : Rat)⟩
def dt : Rat := (27/100 : Rat)
def tol : Rat := (1/1000000 : Rat)
def shape : Cubic := ⟨⟨(0/1 : Rat),(5368709/33554432 : Rat)⟩,⟨(9/100 : Rat),(13367515/33554432 : Rat)⟩,⟨(9/50 : Rat),(8683459/16777216 : Rat)⟩,⟨(27/100 : Rat),(8683459/16777216 : Rat)⟩⟩
def ideal : Cubic := ⟨⟨(0/1 : Rat),(4/25 : Rat)⟩,⟨(9/100 : Rat),(398383/1000000 : Rat)⟩,⟨(9/50 : Rat),(1035149/2000000 : Rat)⟩,⟨(27/100 : Rat),(1035149/2000000 : Rat)⟩⟩
def result : Cubic.Result := .certified

theorem checked : shape.valid dt = true ∧ 0 ≤ tol ∧ law.fit dt = ideal ∧
    shape.bound law = (2853/262144000000 : Rat) ∧ shape.assess law tol = result := by decide +kernel
theorem continuous : Set.BijOn shape.clock (Set.Icc 0 1) (Set.Icc 0 dt) ∧
    shape.Sound law tol result ∧
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → |shape.value u - law.position (shape.clock u)| ≤ (shape.bound law:ℝ)) ∧
    ∀ u : ℝ, ideal.clock u = u*dt ∧ ideal.value u = law.position (u*dt) := by
  refine ⟨Cubic.timeline checked.1,?_,fun _ h k => Cubic.uniform _ _ h k,?_⟩
  · rw [← checked.2.2.2.2]
    exact Cubic.sound .. 
  · rw [← checked.2.2.1]
    exact (AxisLaw.fit_exact law (dt:=dt) (by decide +kernel)).2
#print axioms checked
#print axioms continuous
end ProofMotion.Takes_after_5
