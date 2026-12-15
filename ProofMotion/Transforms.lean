import ProofMotion.Frame
import ProofMotion.Dynamics

/-! Rigid changes of reference frame. The field is rotated with the
apparatus. A translation is applied only to points. -/
namespace ProofMotion
open V3

theorem mirror_involutive (v n : Q3) (hn : 0 < n.sq) :
    (v.mirror n).mirror n = v := by
  rw [mirror,project,(mirror_preserves _ _ hn).2]
  ext <;> simp only [mirror,project,sub_x,sub_y,sub_z,scale_x,scale_y,scale_z] <;> ring

theorem mirror_add (v w n : Q3) :
    (v+w).mirror n = v.mirror n + w.mirror n := by
  have hd : (v+w).dot n = v.dot n+w.dot n := by
    rw [dot_symm,dot_add,dot_symm n v,dot_symm n w]
  simp only [mirror,project,hd]
  ext <;> simp only [add_x,add_y,add_z,sub_x,sub_y,sub_z,scale_x,scale_y,scale_z] <;> ring

theorem mirror_scale (v n : Q3) (s : Rat) :
    (scale s v).mirror n = scale s (v.mirror n) := by
  simp only [mirror,project,scale_dot]
  ext <;> simp only [sub_x,sub_y,sub_z,scale_x,scale_y,scale_z] <;> ring

namespace Pose
variable (p : Pose)

theorem valid_iff : p.valid = true ↔ 0 < p.n.sq ∧ 0 < p.m.sq := decide_eq_true_iff

theorem rotate_add (v w : Q3) : p.rotate (v+w) = p.rotate v+p.rotate w := by
  simp only [rotate,mirror_add]
theorem rotate_scale (s : Rat) (v : Q3) : p.rotate (scale s v) = scale s (p.rotate v) := by
  simp only [rotate,mirror_scale]
theorem rotate_sub (v w : Q3) : p.rotate (v-w) = p.rotate v-p.rotate w := by
  have sub (a b : Q3) : a-b = a+scale (-1) b := by ext <;> simp <;> ring
  rw [sub,rotate_add,rotate_scale,← sub]

theorem point_sub (v w : Q3) : p.point v-p.point w = p.rotate (v-w) := by
  rw [rotate_sub]
  ext <;> simp [point]

theorem point_along (v w : Q3) (s : Rat) :
    p.point (v.along w s) = (p.point v).along (p.rotate w) s := by
  simp only [point,along,rotate_add,rotate_scale]
  ext <;> simp [add_assoc]

theorem step_commutes (b : State) (field : Q3) (t : Rat) :
    p.state (b.step field t) = (p.state b).step (p.rotate field) t := by
  simp only [state,State.step,point_along]
  simp only [along,rotate_add,rotate_scale]

variable {p} (hp : p.valid = true)
include hp

theorem preserves_sq (v : Q3) : (p.rotate v).sq = v.sq := by
  obtain ⟨hn,hm⟩ := p.valid_iff.mp hp
  rw [rotate,(mirror_preserves _ _ hm).1,(mirror_preserves _ _ hn).1]

theorem preserves_dot (v w : Q3) : (p.rotate v).dot (p.rotate w) = v.dot w := by
  have h := preserves_sq hp (v+w)
  rw [rotate_add,sq_add,sq_add,preserves_sq hp,preserves_sq hp] at h
  linarith

theorem isometry (v w : Q3) : (p.point v).dist2 (p.point w) = v.dist2 w := by
  rw [dist2,point_sub,preserves_sq hp,dist2]

theorem inverse_rotate (v : Q3) : p.inverse.rotate (p.rotate v) = v := by
  obtain ⟨hn,hm⟩ := p.valid_iff.mp hp
  simp only [inverse,rotate,mirror_involutive _ _ hm,mirror_involutive _ _ hn]

theorem inverse_point (v : Q3) : p.inverse.point (p.point v) = v := by
  rw [point,point,rotate_add,inverse_rotate hp]
  change -p.inverse.rotate p.offset + (p.inverse.rotate p.offset + v) = _
  ext <;> simp

theorem guide_valid (a : Guide) (g : Q3) :
    (p.guide a).valid (p.rotate g) = a.valid g := by
  simp only [Guide.valid,Guide.drive,Guide.delta,guide,point_sub,preserves_dot hp,preserves_sq hp]

theorem event_invariant (a : Guide) (g : Q3) :
    (p.guide a).event (p.rotate g) = a.event g := by
  simp only [Guide.event,Guide.drive,Guide.delta,guide,point_sub,preserves_dot hp,preserves_sq hp]

theorem sample_commutes (a : Guide) (g : Q3) (s : Rat) :
    (p.guide a).sample (p.rotate g) s = p.point (a.sample g s) := by
  simp only [Guide.sample,Guide.rate,event_invariant hp]
  split
  · rfl
  · simp only [guide,Guide.delta,point_sub,point_along,rotate_scale]

theorem scene_commutes (w : System) (s : Rat) :
    (p.scene w).atSq s = (w.atSq s).map p.point := by
  simp only [scene,System.atSq,List.map_map,Function.comp_def,sample_commutes hp]

theorem continuous_isometry (a b : Guide) (g : Q3) (t : ℝ) :
    ((p.guide a).position (p.rotate g) t).dist2 ((p.guide b).position (p.rotate g) t) =
    (a.position g t).dist2 (b.position g t) := by
  have hrot (u v : Q3) (s : ℝ) :
      (u.real.along v.real s).sq = ((p.rotate u).real.along (p.rotate v).real s).sq := by
    simp only [sq_along,← real_sq,← real_dot,preserves_dot hp,preserves_sq hp]
  have hrate (c : Guide) : (p.guide c).rate (p.rotate g) = p.rotate (c.rate g) := by
    rw [Guide.rate,event_invariant hp,Guide.rate,rotate_scale]
    simp only [Guide.delta,guide,point_sub]
  have mixed (u v w : Q3) (s : ℝ) :
      ((p.point u).real).dist2 ((p.point v).real.along (p.rotate w).real s) =
      u.real.dist2 (v.real.along w.real s) := by
    have hneg : -(p.rotate w).real = (p.rotate (-w)).real := by
      have neg (v : Q3) : -v = scale (-1) v := by ext <;> simp
      rw [← real_neg,neg,neg w,rotate_scale]
    simp only [dist2,sub_along,← real_sub,point_sub,hneg]
    exact (hrot (u-v) (-w) s).symm.trans (by rw [real_neg])
  simp only [Guide.position,Guide.center,event_invariant hp,hrate]
  split <;> split
  · rw [← real_dist2,← real_dist2]
    exact congrArg (fun x : Rat => (x:ℝ)) (isometry hp _ _)
  · exact mixed _ _ _ _
  · rw [dist2_symm,dist2_symm _ (b.stop.real)]
    exact mixed _ _ _ _
  · simp only [dist2,along_sub_along,guide,← real_sub,point_sub,← rotate_sub]
    exact (hrot _ _ _).symm

end Pose
end ProofMotion
