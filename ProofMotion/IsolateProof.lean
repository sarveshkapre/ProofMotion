import ProofMotion.Factor

/-! Certification of real first-contact intervals. A returned bracket
contains at least one contact, excludes every earlier time and has width
at most 2⁻ⁿ times the time horizon. By compactness it contains a least
contact. These claims also apply when the contact is a single instant. -/

namespace ProofMotion.Arc
open V3
noncomputable section

def Encloses (p : Arc) (d : Rat) (bits : Nat) : Enclosure → Prop
  | .clear => ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (d:ℝ) < (p.eval t).sq
  | .bracket lo hi =>
    0 ≤ (lo:ℝ) ∧ (lo:ℝ) ≤ hi ∧ (hi:ℝ) ≤ 1 ∧ (hi:ℝ)-lo ≤ 1/2^bits ∧
    (∃ u : ℝ, (lo:ℝ) ≤ u ∧ u ≤ hi ∧ (p.eval u).sq ≤ (d:ℝ)) ∧
    ∀ t : ℝ, 0 ≤ t → t < lo → (d:ℝ) < (p.eval t).sq
  | .unresolved => True

variable {p : Arc} {q : Probe} {d l h : Rat} {bits : Nat}

private theorem left_bracket (v : p.left.Encloses d bits (.bracket l h)) :
    p.Encloses d (bits+1) (.bracket ((0+l)/2) ((0+h)/2)) := by
  obtain ⟨a,b,c,w,⟨u,i,j,k⟩,before⟩ := v
  simp only [Encloses,Rat.cast_div,Rat.cast_zero,Rat.cast_add,Rat.cast_ofNat,
    zero_add,pow_succ,← div_div]
  refine ⟨by linarith,by linarith,by linarith,by linarith,⟨u/2,by linarith,by linarith,?_⟩,?_⟩
  · rwa [subdivide_left] at k
  · intro t ht hu
    have r := before (2*t) (by linarith) (by linarith)
    rwa [subdivide_left,show 2*t/2=t by ring] at r

private theorem right_part (a : p.left.Encloses d bits .clear) {x : Enclosure}
    (b : p.right.Encloses d bits x) : p.Encloses d (bits+1) (x.twice 1) := by
  have fst : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → (d:ℝ) < (p.eval t).sq := by
    intro t ht hu
    have r := a (2*t) (by linarith) (by linarith)
    rwa [subdivide_left,show 2*t/2=t by ring] at r
  cases x with
  | unresolved => trivial
  | clear =>
    intro t ht hu
    rcases le_total t (1/2) with k|k
    · exact fst t ht k
    have r := b (2*t-1) (by linarith) (by linarith)
    rwa [subdivide_right,show (1+(2*t-1))/2=t by ring] at r
  | bracket l h =>
    obtain ⟨e,f,g,w,⟨u,i,j,k⟩,before⟩ := b
    simp only [Enclosure.twice,Encloses,Rat.cast_div,Rat.cast_one,Rat.cast_add,Rat.cast_ofNat,
      pow_succ,← div_div]
    refine ⟨by linarith,by linarith,by linarith,by linarith,
      ⟨(1+u)/2,by linarith,by linarith,?_⟩,?_⟩
    · rwa [subdivide_right] at k
    · intro t ht hu
      rcases le_total t (1/2) with z|z
      · exact fst t ht z
      have r := before (2*t-1) (by linarith) (by linarith)
      rwa [subdivide_right,show (1+(2*t-1))/2=t by ring] at r

private theorem at_start (s : p.a.sq ≤ d) : p.Encloses d bits (.bracket 0 0) := by
  have a : (p.eval 0).sq ≤ (d:ℝ) := by simpa using (Rat.cast_le (K:=ℝ)).mpr s
  simp only [Encloses,Rat.cast_zero]
  exact ⟨le_rfl,le_rfl,zero_le_one,by rw [sub_self]; positivity,⟨0,le_rfl,le_rfl,a⟩,
    fun _ lo hi => False.elim ((not_lt_of_ge lo) hi)⟩

private theorem at_leaf (ok : q.Supports p d) (e : p.c.sq ≤ d ∨ q.straddles = true) :
    p.Encloses d 0 (.bracket 0 1) := by
  simp only [Encloses,Rat.cast_zero,Rat.cast_one,pow_zero,div_one,sub_zero]
  refine ⟨le_rfl,zero_le_one,le_rfl,le_rfl,?_,fun _ lo hi => False.elim ((not_lt_of_ge lo) hi)⟩
  rcases e with h|h
  · exact ⟨1,zero_le_one,le_rfl,by simpa using (Rat.cast_le (K:=ℝ)).mpr h⟩
  · obtain ⟨t,a,b,k⟩ := Probe.root ok h
    exact ⟨t,a,b,k.le⟩

theorem search_sound (ok : q.Supports p d) (n : Nat) :
    p.Encloses d n (p.search d q n) := by
  induction n generalizing p q with
  | zero =>
    rw [search]
    split
    next h => exact separated_sound h
    split
    next h => exact at_start h
    split
    next h => exact at_leaf ok h
    exact True.intro
  | succ n ih =>
    rw [search]
    split
    next h => exact separated_sound h
    split
    next h => exact at_start h
    have v := ih (Probe.left_supports ok)
    cases hx : p.left.search d q.left n with
    | clear =>
      rw [hx] at v
      exact right_part v (ih (Probe.right_supports ok))
    | bracket l h =>
      rw [hx] at v
      exact left_bracket v
    | unresolved => exact True.intro

theorem isolate_sound (p : Arc) (d : Rat) (n : Nat) :
    p.Encloses d n (p.isolate d n) := search_sound (p.probe_supports d) n

theorem least (v : p.Encloses d bits (.bracket l h)) :
    ∃ u : ℝ, (l:ℝ) ≤ u ∧ u ≤ (h:ℝ) ∧ (p.eval u).sq ≤ (d:ℝ) ∧
      ∀ t : ℝ, 0 ≤ t → t < u → (d:ℝ) < (p.eval t).sq := by
  obtain ⟨_,_,_,_,⟨t,tl,th,tv⟩,before⟩ := v
  have c : Continuous fun u : ℝ => (p.eval u).sq := by
    simp only [eval,V3.sq,dot,add_x,scale_x,add_y,scale_y,add_z,scale_z]
    fun_prop
  have s : IsCompact (Set.Icc (l:ℝ) (h:ℝ) ∩ {u : ℝ | (p.eval u).sq ≤ (d:ℝ)}) :=
    isCompact_Icc.inter_right (isClosed_le c continuous_const)
  obtain ⟨u,⟨⟨ul,uh⟩,uv⟩,isLeast⟩ := s.exists_isLeast ⟨t,⟨tl,th⟩,tv⟩
  refine ⟨u,ul,uh,uv,?_⟩
  intro x hx xu
  rcases lt_or_ge x (l:ℝ) with hl|hl
  · exact before x hx hl
  · exact lt_of_not_ge fun h => (not_le_of_gt xu) (isLeast ⟨⟨hl,xu.le.trans uh⟩,h⟩)

end
end ProofMotion.Arc

namespace ProofMotion
open V3
noncomputable section

/-- Times are ordinary seconds. The executable returns fractional endpoints.
The public time interface multiplies them by the (positive) duration. -/
def Timed (distance : ℝ → ℝ) (d dt : ℝ) (bits : Nat) : Enclosure → Prop
  | .unresolved => True
  | .clear => ∀ t : ℝ, 0 ≤ t → t ≤ dt → d < distance t
  | .bracket l h =>
    0 ≤ (l:ℝ)*dt ∧ (h:ℝ)*dt ≤ dt ∧ (h:ℝ)*dt - (l:ℝ)*dt ≤ dt / 2^bits ∧
    ∃ t : ℝ, (l:ℝ)*dt ≤ t ∧ t ≤ (h:ℝ)*dt ∧ distance t ≤ d ∧
      ∀ s : ℝ, 0 ≤ s → s < t → d < distance s

theorem Arc.encloses_timed {p : Arc} {e : Enclosure} {d : Rat} {dt : ℝ}
    {distance : ℝ → ℝ} {bits : Nat} (h : p.Encloses d bits e) (hd : 0 < dt)
    (key : ∀ u, distance (u*dt) = (p.eval u).sq) : Timed distance d dt bits e := by
  cases e with
  | unresolved => trivial
  | clear =>
    intro t ht hu
    have k := h (t/dt) (div_nonneg ht hd.le) ((div_le_one hd).mpr hu)
    rwa [← key,div_mul_cancel₀ _ hd.ne'] at k
  | bracket l r =>
    obtain ⟨v,lo,hi,ok,earlier⟩ := Arc.least h
    obtain ⟨a,_,b,w,_,_⟩ := h
    refine ⟨mul_nonneg a hd.le,mul_le_of_le_one_left hd.le b,?_,
      v*dt,mul_le_mul_of_nonneg_right lo hd.le,mul_le_mul_of_nonneg_right hi hd.le,
      by rwa [key],?_⟩
    · rw [← sub_mul]
      refine (mul_le_mul_of_nonneg_right w hd.le).trans_eq ?_
      ring
    · intro s hs hlt
      have x := earlier (s/dt) (div_nonneg hs hd.le) ((div_lt_iff₀ hd).mpr hlt)
      rwa [← key,div_mul_cancel₀ _ hd.ne'] at x

theorem firstAccelerated_sound (a b : State) (g h : Q3) (ra rb dt : Rat)
    (bits : Nat) (ht : 0 < dt) :
    Timed (fun t => ((a.flow g).path t).dist2 ((b.flow h).path t))
      (((ra:ℝ)+rb)^2) dt bits (firstAccelerated a b g h ra rb dt bits) := by
  have he : (((ra+rb)*(ra+rb) : Rat):ℝ) = ((ra:ℝ)+rb)^2 := by simp [pow_two]
  rw [← he]
  apply Arc.encloses_timed (Arc.isolate_sound ..) (Rat.cast_pos.mpr ht)
  intro u
  simp only [Arc.relative_exact, Arc.flight_exact, dist2]
end
end ProofMotion
