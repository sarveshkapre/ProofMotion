import BrokenCircle.Setup
import ProofMotion.Isochrony
import ProofMotion.Dynamics

/-! A single edited coordinate, with timing and separation independently
derived from the same guide lists that drive the renderer. -/
namespace BrokenCircle
open ProofMotion V3
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem edit : displaced.start-original.start = (⟨-1/20,0,0⟩ : Q3) ∧
    displaced.radius = original.radius ∧ displaced.stop = original.stop := by decide +kernel

theorem control_safe : control.Certified := (System.safe_iff _).mp (by decide +kernel)
theorem changed_safe : changed.Certified := (System.safe_iff _).mp (by decide +kernel)

theorem early_value : early = 400/981 := by decide +kernel
theorem late_value : late = 1765/3924 := by decide +kernel
theorem old_clock_fails : ¬ changed.lastEvent ≤ control.lastEvent := by decide +kernel

theorem displaced_valid : displaced.valid gravity = true := by decide +kernel
theorem displaced_event : displaced.event gravity = late := by decide +kernel

theorem control_sync : ∀ a ∈ control.guides, a.arrival gravity = Real.sqrt early :=
  (System.allAt_iff control_safe.1 (show 0 ≤ early by decide +kernel)).mp (by decide +kernel)

theorem displaced_later : displaced.arrival gravity = Real.sqrt late ∧
    Real.sqrt (early:ℝ) < displaced.arrival gravity := by
  have hp : (0:ℝ) ≤ early := Rat.cast_nonneg.mpr (by decide +kernel)
  have h : (early:ℝ) < late := Rat.cast_lt.mpr (by decide +kernel)
  rw [Guide.arrival,displaced_event]
  exact ⟨rfl, Real.sqrt_lt_sqrt hp h⟩

theorem four_stopped_one_in_flight :
    (∀ a ∈ unchanged, a.position gravity (Real.sqrt early) = a.stop.real) ∧
    displaced.position gravity (Real.sqrt early) ≠ displaced.stop.real := by
  have ht := Real.sqrt_nonneg (early:ℝ)
  constructor
  · intro a ha
    have hm : a ∈ control.guides := List.mem_cons_of_mem _ ha
    exact (Guide.first_arrival (control_safe.1.2 a hm) ht).mpr (control_sync a hm).le
  · exact fun hh => (not_le.mpr displaced_later.2) ((Guide.first_arrival displaced_valid ht).mp hh)

theorem both_times :
    (6385508:ℝ)/10000000 ≤ Real.sqrt early ∧ Real.sqrt early < (6385509:ℝ)/10000000 ∧
    (6706684:ℝ)/10000000 ≤ Real.sqrt late ∧ Real.sqrt late < (6706685:ℝ)/10000000 := by
  have h1 := Guide.interval (a:=original) (g:=gravity)
    (l:=6385508/10000000) (h:=6385509/10000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h2 := Guide.interval displaced_valid (l:=6706684/10000000) (h:=6706685/10000000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [control_sync original (by simp [control])] at h1
  rw [displaced_later.1] at h2
  simp only [Rat.cast_div,Rat.cast_ofNat] at h1 h2
  exact ⟨h1.1,h1.2,h2⟩

theorem delay_milliseconds :
    32.1175 < (Real.sqrt late - Real.sqrt early)*1000 ∧
    (Real.sqrt late - Real.sqrt early)*1000 < 32.1177 := by
  obtain ⟨a,b,c,d⟩ := both_times
  constructor <;> linarith

theorem at_four :
    displaced.sample gravity early = (⟨-561/7060,-14/25,66/1765⟩ : Q3) ∧
    displaced.remaining2 gravity early = 1089 / 141200 := by decide +kernel

theorem left_millimetres :
    let p := displaced.position gravity (Real.sqrt early)
    let mm := 1000*Real.sqrt (p.dist2 displaced.stop.real)
    8782/100 < mm ∧ mm < 87821/1000 := by
  have h := congrArg (fun r : Rat => (r:ℝ)) at_four.2
  dsimp only [Guide.remaining2] at h
  rw [real_dist2,Guide.sample_time _ _ (show 0 ≤ early by decide +kernel)] at h
  dsimp only
  rw [h]
  simp only [Rat.cast_div,Rat.cast_ofNat]
  have hh : (Real.sqrt ((1089:ℝ)/141200))^2 = 1089/141200 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg ((1089:ℝ)/141200)
  constructor <;> nlinarith

theorem radii (s : ℝ) :
    ringRadius (981/100) early s = 1 - 981*s/400 ∧
    ringRadius (981/100) late s = 353/320 - 981*s/400 ∧
    ringRadius (981/100) late s - ringRadius (981/100) early s = 33/320 := by
  rw [late_value,early_value]
  simp only [ringRadius,Rat.cast_div,Rat.cast_ofNat]
  exact ⟨by ring,by ring,by ring⟩

theorem two_circles {s : ℝ} (hs : s < early) :
    let p := displaced.center gravity s - displaced.stop.real
    InRing p (1-981*s/400 + 33/320) ∧ ¬ InRing p (1-981*s/400) ∧
      ∀ a ∈ unchanged, InRing (a.center gravity s-a.stop.real) (1-981*s/400) := by
  have hl : (early:ℝ) < late := Rat.cast_lt.mpr (by decide +kernel)
  have hh : s < displaced.event gravity := displaced_event ▸ (hs.trans hl)
  have he := Guide.on_circle_iff (a:=displaced) (g:=981/100) displaced_valid (by decide +kernel) hh
  have r := radii s
  have hrad : 1-981*s/400+33/320 = ringRadius (981/100) late s := by linarith [r.2.1]
  dsimp only
  rw [hrad,← r.1]
  refine ⟨(he _).mpr (congrArg (fun x : Rat => (x:ℝ)) displaced_event),?_,?_⟩
  · intro h
    have h' := (he _).mp h
    change (displaced.event gravity:ℝ) = early at h'
    rw [displaced_event] at h'
    exact hl.ne h'.symm
  · intro a ha
    have hm : a ∈ control.guides := List.mem_cons_of_mem _ ha
    have hv : a.valid gravity = true := control_safe.1.2 a hm
    have hd : ∀ b ∈ unchanged,b.start.y = b.stop.y := by decide +kernel
    have ht : a.event gravity = early := by
      have h : ∀ b ∈ unchanged,b.event gravity = early := by decide +kernel
      exact h a ha
    exact (Guide.on_circle_iff (g:=981/100) hv (hd a ha)
      (show s < (a.event gravity:ℝ) by rw [ht]; exact hs) _).mpr (congrArg (fun x : Rat => (x:ℝ)) ht)
end BrokenCircle
