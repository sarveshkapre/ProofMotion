import ProofMotion.Design
import ProofMotion.Isochrony

namespace ProofMotion
open V3
namespace Guide
variable {a : Guide} {g : Q3} {e : Rat}

theorem retimed_displacement (a : Guide) (g : Q3) (e : Rat) :
    (a.retime g e).delta = scale (e/a.event g) a.delta := by
  ext <;> simp [delta,retime]

theorem retimed_valid (ha : a.valid g = true) (he : 0 < e) :
    (a.retime g e).valid g = true := by
  have hr := div_pos he (event_pos ha)
  obtain ⟨hs,hd,hp⟩ := valid_iff.mp ha
  rw [valid_iff,drive,retimed_displacement,sq_scale,dot_scale]
  exact ⟨mul_pos (pow_pos hr 2) hs,mul_pos hr hd,hp⟩

theorem retimed_event (ha : a.valid g = true) (he : 0 < e) :
    (a.retime g e).event g = e := by
  have hv := event_pos ha
  have hd := (valid_iff.mp ha).2.1
  have hr := div_pos he hv
  have h : a.event g * a.drive g = 2*a.delta.sq := div_mul_cancel₀ _ hd.ne'
  rw [event,drive,retimed_displacement,sq_scale,dot_scale]
  change 2*((e/a.event g)^2*a.delta.sq)/((e/a.event g)*a.drive g) = e
  rw [div_eq_iff (mul_pos hr hd).ne']
  field_simp
  linear_combination -(e^2*a.event g)*h

theorem retimed_rate (ha : a.valid g = true) (he : 0 < e) :
    (a.retime g e).rate g = a.rate g := by
  rw [rate,retimed_event ha he,retimed_displacement,scale_scale,rate]
  congr 1
  rw [← mul_div_assoc,one_div,inv_mul_cancel₀ he.ne']

theorem retimed_unique (ha : a.valid g = true) (he : 0 < e) {b : Guide}
    (hb : b.valid g = true) (ht : b.event g = e) (hs : b.stop = a.stop)
    (hr : b.rate g = a.rate g) : b.start = (a.retime g e).start := by
  have hu := at_event hb
  rw [ht,hs,hr,← retimed_rate ha he] at hu
  have ht' := at_event (retimed_valid ha he)
  rw [retimed_event ha he] at ht'
  have h : b.start.along ((a.retime g e).rate g) e =
      (a.retime g e).start.along ((a.retime g e).rate g) e := hu.trans ht'.symm
  have hx := congrArg V3.x h
  have hy := congrArg V3.y h
  have hz := congrArg V3.z h
  ext <;> simp [along] at hx hy hz <;> assumption

/-- The start correction is exactly the remaining displacement at
the desired earlier instant. The slope stays fixed. -/
theorem move_by_remaining (ha : a.valid g = true) (he : e ≤ a.event g) :
    (a.retime g e).start - a.start = a.stop - a.sample g e := by
  have h : a.sample g e = a.start.along (a.rate g) e := by
    rcases lt_or_eq_of_le he with h|rfl
    · exact if_neg (not_le.mpr h)
    · rw [sample,if_pos le_rfl,at_event ha]
  rw [h]
  ext <;> simp [retime,along,rate] <;> ring

theorem retime_id (ha : a.valid g = true) : a.retime g (a.event g) = a := by
  have h : a.start = (a.retime g (a.event g)).start :=
    retimed_unique ha (event_pos ha) ha rfl rfl rfl
  exact congrArg (fun v => Guide.mk v a.stop a.radius) h.symm
end Guide

theorem System.synchronized {w : System} (h : w.Valid) {e : Rat} (he : 0 < e) :
    (w.synchronize e).Valid ∧
    ∀ a ∈ (w.synchronize e).guides, a.arrival w.field = Real.sqrt e := by
  have hv : (w.synchronize e).Valid := by
    refine ⟨?_,?_⟩
    · simp [synchronize,h.1]
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact Guide.retimed_valid (h.2 _ hb) he
  refine ⟨hv,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [Guide.arrival,Guide.retimed_event (h.2 _ hb) he]
end ProofMotion
