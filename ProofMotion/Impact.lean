import ProofMotion.Algebra

/-!
The isolated normal impulse law. Smooth bodies, strictly positive masses,
an approaching pair and coefficient of restitution in [0,1]. The response
is valid at contact. Multi-contact scheduling is deliberately separate.
-/
namespace ProofMotion.Impact
open V3
variable {c : Impact}

theorem admissible_iff : c.admissible = true ↔
    0 < c.massA ∧ 0 < c.massB ∧ 0 < c.normal.sq ∧
    0 ≤ c.restitution ∧ c.restitution ≤ 1 ∧ c.incoming < 0 := decide_eq_true_iff

theorem momentum (h : c.admissible = true) :
    scale c.massA c.outA + scale c.massB c.outB =
    scale c.massA c.va + scale c.massB c.vb := by
  obtain ⟨ha,hb,_⟩ := admissible_iff.mp h
  ext <;> simp [outA,outB] <;> field_simp <;> ring

theorem normal_speed (h : c.admissible = true) :
    (c.outA-c.outB).dot c.normal = -c.restitution*c.incoming := by
  obtain ⟨ha,hb,hn,_⟩ := admissible_iff.mp h
  have hs := add_pos ha hb
  have he : c.normal.dot c.va - c.normal.dot c.vb = c.incoming := by
    rw [← dot_sub,dot_symm]; rfl
  rw [dot_symm, dot_sub, outA, outB, dot_add, dot_sub, dot_scale,dot_scale,
    impulse,dot_scale]
  change c.normal.dot c.va + 1 / c.massA * (_ * c.normal.sq) -
    (c.normal.dot c.vb - 1 / c.massB * (_ * c.normal.sq)) = _
  rw [sub_eq_iff_eq_add.mp he]
  field_simp
  ring

theorem separating (h : c.admissible = true) : 0 ≤ (c.outA-c.outB).dot c.normal := by
  obtain ⟨_,_,_,he,_,hv⟩ := admissible_iff.mp h
  rw [normal_speed h]
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr he) hv.le

theorem tangential (t : Q3) (ht : t.dot c.normal = 0) :
    t.dot c.outA = t.dot c.va ∧ t.dot c.outB = t.dot c.vb := by
  simp [outA,outB,impulse,dot_add,dot_sub,dot_scale,ht]

private theorem work (h : c.admissible = true) :
    c.kinetic c.outA c.outB - c.kinetic c.va c.vb =
      c.impulse.dot (c.va-c.vb) + (1/c.massA+1/c.massB)*c.impulse.sq/2 := by
  obtain ⟨ha,hb,_⟩ := admissible_iff.mp h
  unfold kinetic outA outB
  rw [sq_add,sq_sub,sq_scale,sq_scale,dot_scale,dot_scale,
    dot_sub,dot_symm c.va,dot_symm c.vb]
  field_simp
  ring

theorem dissipation (h : c.admissible = true) :
    c.kinetic c.va c.vb - c.kinetic c.outA c.outB = c.lost := by
  obtain ⟨ha,hb,hn,_⟩ := admissible_iff.mp h
  have hs := add_pos ha hb
  have he : c.normal.dot (c.va-c.vb) = c.incoming := dot_symm ..
  rw [← neg_sub,work h,impulse,scale_dot,sq_scale,he,lost]
  field_simp
  ring

theorem passive (h : c.admissible = true) :
    c.kinetic c.outA c.outB ≤ c.kinetic c.va c.vb := by
  obtain ⟨ha,hb,hn,h0,h1,_⟩ := admissible_iff.mp h
  rw [← sub_nonneg,dissipation h,lost]
  have he : 0 ≤ 1-c.restitution*c.restitution := by nlinarith
  rw [mul_assoc _ c.incoming c.incoming]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg he ha.le) hb.le)
    (mul_self_nonneg _)) (by positivity)

theorem elastic (h : c.admissible = true) (he : c.restitution = 1) :
    c.kinetic c.outA c.outB = c.kinetic c.va c.vb := by
  have hh := dissipation h
  symm
  simpa [lost,he,sub_eq_zero] using hh
end ProofMotion.Impact
