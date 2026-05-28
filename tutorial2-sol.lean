/- COMP2065 (IFR) - Tutorial 2 -/

variable (P Q R : Prop)

/- Constructive (Intuitionistic) Logic
-- ↔ Prove by evidence
-/

/- Double Negation Introduction -/
theorem dni : P → ¬ ¬ P := by
  intro p
  intro np
  cases (np p)

/- (Constructive direction of) Contraposition -/
theorem cp_to : (P → Q) → ¬ Q → ¬ P := by
  intro p2q nq p
  apply nq
  apply p2q
  exact p

/- Classical Logic
-- ↔ Can be proved by adding Law of Excluded Middle (em) : P ∨ ¬ P
-- ↔ Can be checked by building truth table˘
-/

open Classical

/- Double Negation Elimination -/
theorem dne : ¬ ¬ P → P := by
  cases (em P) with
  | inl p =>
    intro _
    exact p
  | inr np =>
    intro nnp
    have f : False := by
      apply nnp
      exact np
    cases f

/- P      ¬ P     ¬ ¬ P   ¬ ¬ P → P
-- True   False   True    True
-- False  True    Flase   True
-/

/- Pierce's Law -/
theorem pierce : ((P → Q) → P) → P := by
  cases (em P) with
  | inl p =>
    intro _
    exact p
  | inr np =>
    intro p2q2p
    apply p2q2p
    intro p
    have f : False := by
      apply np
      exact p
    cases f

/- (Classical direction of) Contraposition -/
theorem cp_from : (¬ Q → ¬ P) → P → Q := by
  intro nq2np p
  cases (em Q) with
  | inl q =>
    exact q
  | inr nq =>
  have f : False := by
    apply nq2np
    exact nq
    exact p
  cases f

/- All Classical Tautuologies are equivalent:
-- Law of Excluded Middle ↔
-- Double Negation Elimination ↔
-- Pierce's Law ↔
-- Classical direction of Contraposition ↔
-- Classical direction of De Morgan's Law ↔
-- ...
-/

/- Try to prove em using other classical laws -/

theorem em_pierce : P ∨ ¬ P := by
  have h : ((P ∨ ¬ P → False) → P ∨ ¬ P) → P ∨ ¬ P := by
    exact (pierce (P ∨ ¬ P) False)
  apply h
  intro nem
  right
  intro p
  apply nem
  left
  exact p

theorem em_dne : P ∨ ¬ P := by
  have h : ¬ ¬ (P ∨ ¬ P) → P ∨ ¬ P := by
    exact dne (P ∨ ¬ P)
  apply h
  intro nem
  apply nem
  right
  intro p
  apply nem
  left
  exact p

/- No Provable
-- ↔ Can find counterexample by building truth table
-/

example : P ∧ ¬ P := by sorry

/- P     ¬ P    P ∧ ¬ P
-- True  False  False
-- False Ture   False
-/

example : ¬ P → P := by sorry

/- P     ¬ P   ¬ P → P
-- True  False True
-- False True  False
-/

example : ¬ (P ∨ ¬ P) := by sorry
