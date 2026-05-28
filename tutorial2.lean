/- COMP2065 (IFR) - Tutorial 2 -/

variable (P Q R : Prop)

/- Constructive (Intuitionistic) Logic
-- ↔ Prove by evidence
-/

/- Double Negation Introduction -/
theorem dni : P → ¬ ¬ P := by
  intro p
  intro np
  apply np
  assumption

/- (Constructive direction of) Contraposition -/
theorem cp_to : (P → Q) → ¬ Q → ¬ P := by
  intro p2q nq p
  apply nq
  apply p2q
  assumption

/- Classical Logic
-- ↔ Can be proved by adding Law of Excluded Middle (em) : P ∨ ¬ P
-- ↔ Can be checked by building truth table
-/

open Classical

#check em

/- Double Negation Elimination -/
theorem dne : ¬ ¬ P → P := by
  have ponp : P ∨ ¬ P := by
    exact (em P)
  cases ponp with
  | inl p =>
    intro _
    assumption
  | inr np =>
    intro nnp
    have f : False := by
      apply nnp
      assumption
    cases f

/- P      ¬ P     ¬ ¬ P   ¬ ¬ P → P
-- Ture   False   True    True
-- False  True    False   True
-/

/- Pierce's Law -/
theorem pierce : ((P → Q) → P) → P := by
  have ponp : P ∨ ¬ P := by
    exact (em P)
  cases ponp with
  | inl p =>
    intro _
    assumption
  | inr np =>
    intro p2q2p
    apply p2q2p
    intro p
    have f : False := by
      apply np
      assumption
    cases f

/- (Classical direction of) Contraposition -/
theorem cp_from : (¬ Q → ¬ P) → P → Q := by
  intro nq2np p
  have qonq : Q ∨ ¬ Q := by
    exact (em Q)
  cases qonq with
  | inl q =>
    assumption
  | inr nq =>
    have f : False := by
      apply nq2np
      assumption
      assumption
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
  sorry

theorem em_dne : P ∨ ¬ P := by
-- dne : ¬ ¬ P → P
  have h : ¬ ¬ (P ∨ ¬ P) → P ∨ ¬ P := by
    exact (dne (P ∨ ¬ P))
  apply h
  intro nemp
  apply nemp
  right
  intro p
  apply nemp
  left
  assumption

/- No Provable
-- ↔ Can find counterexample by building truth table
-/

example : P ∧ ¬ P := by sorry

/- P     ¬ P    P ∧ ¬ P
-- True  False  False
-- False True   True
-/

example : ¬ P → P := by sorry

/- P     ¬ P   ¬ P → P
-/

example : ¬ (P ∨ ¬ P) := by sorry
