import ProofMesh
import ProofMotion.Guides

/-! Bridge to ProofMesh. A moving mesh is given in world coordinates at
release. Every vertex undergoes the same translation as the guide center.
The comparison is of triangle surfaces. Starting inside a closed volume
without surface contact does not count as a surface intersection. -/
namespace ProofMotion.Surface
open ProofMesh ProofMesh.Spec ProofMesh.Algorithm ProofMesh.Proof

/-- Reference decision procedure for small inputs. Witnesses via
ProofMesh.Proof.accepts avoid factorial link enumeration for larger inputs. -/
def inspect (m : Mesh) (ds : List Dimension := []) : Bool :=
  decide (0 < m.denominator) && indices m && nondegenerate m &&
  closedManifold m && embeddedDecision m && ds.all (extent m)

theorem inspect_iff (m : Mesh) (ds : List Dimension) :
    inspect m ds = true ↔ Certified m ds := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,indices_correct,
    nondegenerate_correct,closedManifold_correct,embeddedDecision_correct,
    List.all_eq_true,extent_correct]
  constructor
  · rintro ⟨⟨⟨⟨⟨hp,hi⟩,hd⟩,hm⟩,he⟩,hs⟩
    exact ⟨hp,hi,hd,hm,he,hs⟩
  · rintro ⟨hp,hi,hd,hm,he,hs⟩
    exact ⟨⟨⟨⟨⟨hp,hi⟩,hd⟩,hm⟩,he⟩,hs⟩

def readable (m : Mesh) : Bool :=
  decide (0 < m.denominator ∧ m.faces ≠ [] ∧ ValidIndices m ∧ Nondegenerate m)

def sweep (m n : Mesh) (d : Q3) (tol : Rat) : Sweep :=
  ⟨m,n,⟨d.x,d.y,d.z⟩,tol⟩

def coord (p : R3) : ProofMesh.Axis → ℝ
  | .x => p.x | .y => p.y | .z => p.z

def Near (m n : Mesh) (f h : Face) (d : R3) (tol : Rat) : Prop :=
  ∃ u v : Weights, u.InSimplex ∧ v.InSimplex ∧
    ∀ k, |location m f u k / m.denominator + coord d k -
          location n h v k / n.denominator| ≤ (tol : ℝ)

def Clear (m n : Mesh) (tol : Rat) (d : ℝ → R3) : Prop :=
  ∀ f ∈ m.faces, ∀ h ∈ n.faces, ∀ t : ℝ, 0 ≤ t → ¬Near m n f h (d t) tol

private theorem comp (m n : Mesh) (d : Q3) (tol : Rat) (t : ℝ) (k : ProofMesh.Axis) :
    coord (ProofMotion.V3.scale t d.real) k =
    t * (sweep m n d tol).travel.component k := by cases k <;> rfl

theorem near_iff (m n : Mesh) (f h : Face) (d : Q3) (tol : Rat) (t : ℝ)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    Near m n f h (ProofMotion.V3.scale t d.real) tol ↔ ContactAt (sweep m n d tol) f h t := by
  simp only [Near,ContactAt,comp m n d tol,ht,hu,true_and,sweep]

theorem displacement {a : Guide} {g : Q3} (ha : a.valid g = true)
    {t : ℝ} (ht : t^2 ≤ a.event g) :
    a.position g t - a.start.real =
    ProofMotion.V3.scale (t^2/(a.event g:ℝ)) a.delta.real := by
  rw [Guide.position,Guide.center_left ha ht,Guide.rate,ProofMotion.V3.real_scale]
  ext <;> simp [ProofMotion.V3.along] <;> ring

theorem at_fraction {a : Guide} {g : Q3} (ha : a.valid g = true)
    {s : ℝ} (hl : 0 ≤ s) (hr : s ≤ 1) :
    a.position g (Real.sqrt (s*a.event g)) - a.start.real =
    ProofMotion.V3.scale s a.delta.real := by
  have hp := Guide.event_pos_real ha
  have hh := Real.sq_sqrt (mul_nonneg hl hp.le)
  have hu : Real.sqrt (s*a.event g) ^ 2 ≤ a.event g := by
    rw [hh]; exact mul_le_of_le_one_left hp.le hr
  rw [displacement ha hu,hh,mul_div_cancel_right₀ _ hp.ne']

theorem reached_iff {a : Guide} {g : Q3} (ha : a.valid g = true) (x : R3) :
    (∃ t : ℝ, 0 ≤ t ∧ a.position g t - a.start.real = x) ↔
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ProofMotion.V3.scale s a.delta.real = x := by
  constructor
  · rintro ⟨t,_,rfl⟩
    have hp := Guide.event_pos_real ha
    rcases le_total (t^2) (a.event g:ℝ) with hl|hr
    · exact ⟨_,div_nonneg (sq_nonneg _) hp.le,(div_le_one hp).mpr hl,(displacement ha hl).symm⟩
    · refine ⟨1,zero_le_one,le_rfl,?_⟩
      rw [Guide.position,Guide.center_right hr]
      ext <;> simp [Guide.delta]
  · rintro ⟨s,hl,hr,rfl⟩
    exact ⟨_,Real.sqrt_nonneg _,at_fraction ha hl hr⟩

theorem sweep_iff {a : Guide} {g : Q3} (ha : a.valid g = true) (m n : Mesh) (tol : Rat) :
    SweepClear (sweep m n a.delta tol) ↔
    Clear m n tol (fun t => a.position g t - a.start.real) := by
  constructor
  · intro ok f hf h hh t ht hit
    obtain ⟨s,hs,hu,hx⟩ := (reached_iff ha _).mp ⟨t,ht,rfl⟩
    dsimp only at hit
    rw [← hx] at hit
    obtain ⟨u,v,ha',hb',_,_,hp⟩ := (near_iff _ _ _ _ _ _ _ hs hu).mp hit
    exact ok f hf h hh ⟨u,v,s,ha',hb',hs,hu,hp⟩
  · rintro ok f hf h hh ⟨u,v,s,ha',hb',hs,hu,hp⟩
    have hit := (near_iff m n f h a.delta tol s hs hu).mpr ⟨u,v,ha',hb',hs,hu,hp⟩
    obtain ⟨t,ht,hx⟩ := (reached_iff ha _).mpr ⟨s,hs,hu,rfl⟩
    apply ok f hf h hh t ht
    dsimp only
    rw [hx]
    exact hit

/-- Exact all-real-time decision for translation, including the catch.
Use supplied evidence when direct elimination would be expensive. -/
theorem sweep_decision {a : Guide} {g : Q3} (ha : a.valid g = true) (m n : Mesh) (tol : Rat) :
    sweepClear (sweep m n a.delta tol) = true ↔
    Clear m n tol (fun t => a.position g t - a.start.real) :=
  (sweep_clear_correct _).trans (sweep_iff ha _ _ _)

theorem evidence_clear {a : Guide} {g : Q3} (ha : a.valid g = true) {m n : Mesh}
    {tol : Rat} {es : List (List (List Rat))}
    (ok : sweepEvidenceClear (sweep m n a.delta tol) es = true) :
    Clear m n tol (fun t => a.position g t - a.start.real) :=
  (sweep_iff ha _ _ _).mp (sweep_clear_of_evidence _ _ ok)

theorem evidence_contact {a : Guide} {g : Q3} (ha : a.valid g = true) {m n : Mesh}
    {tol : Rat} {f h : Face} (hf : f ∈ m.faces) (hh : h ∈ n.faces)
    {x : Fin 7 → Rat}
    (ok : Linear.assignmentWorks (sweepSystem (sweep m n a.delta tol) f h) x = true) :
    let t := Real.sqrt ((x 6:ℝ)*a.event g)
    0 ≤ t ∧ Near m n f h (a.position g t - a.start.real) tol := by
  have ht := (sweep_contact_of_evidence _ _ _ hf hh x ok).2
  obtain ⟨u,v,hu,hv,hl,hr,hc⟩ := ht
  dsimp only
  refine ⟨Real.sqrt_nonneg _,?_⟩
  rw [at_fraction ha hl hr]
  exact (near_iff _ _ _ _ _ _ _ hl hr).mpr ⟨u,v,hu,hv,hl,hr,hc⟩

end ProofMotion.Surface
