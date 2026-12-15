import ProofMotion.Packed

namespace ProofMotion.Tape

/-- Adjacent chunks must use the next clock index. -/
theorem join {N i : Nat} {w : System} {c : Clock} {xs ys : List Nat}
    (a : Matches N w c i xs) (b : Matches N w c (i+xs.length) ys) :
    Matches N w c i (xs++ys) := by
  induction xs generalizing i with
  | nil => exact b
  | cons x xs ih =>
    rw [List.cons_append,Matches]
    rw [Matches] at a
    refine ⟨a.1,ih a.2 ?_⟩
    simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using b

theorem constant {N i p : Nat} {w : System} {c : Clock}
    (a : Matches N w c 0 [p]) (hc : c.step = 0) (n : Nat) :
    Matches N w c i (List.replicate n p) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ,Matches]
    have eq : c.time i = c.time 0 := by simp [Clock.time,hc]
    rw [eq]
    exact ⟨a.1,ih⟩

/-- One complete verified strip. The geometry must pass continuous safety,
the clock must be nonnegative and monotone, and the row count must agree. -/
structure Strip (N : Nat) (w : System) (c : Clock) (count : Nat) (ps : List Nat) : Prop where
  certified : w.Certified
  unit : 0 < c.unitSq
  offset : 0 ≤ c.offset
  step : 0 ≤ c.step
  length : ps.length = count
  fidelity : Matches N w c 0 ps

theorem Strip.frame {N count : Nat} {w : System} {c : Clock} {ps : List Nat}
    (h : Strip N w c count ps) (i : Fin count) :
    let j : Fin ps.length := ⟨i.val, h.length.symm ▸ i.isLt⟩
    Row N (ps.get j) (w.positions (c.time i.val)) := by
  dsimp only
  simpa using matches_at h.fidelity ⟨i.val,by rw [h.length]; exact i.isLt⟩

end ProofMotion.Tape
