/- COMP2065 (IFR) - Tutorial 1 -/

variable {P Q R : Prop}

/-
-- implication (→) A → B.   \r
-- conjunction (∧) A ∧ B.   \and
-- disjunction (∨) A ∨ B.   \or
-- negation (¬) ¬ A.       \not or \neg
-- equivalence (↔) A ↔ B.   \iff or \<->
-- true : True
-- false : False
-/

example : P → P := by
  intro p
  exact p

example : P ∧ Q → Q ∧ P := by
  intro pq
  cases pq with
  | intro p q =>
    constructor
    . exact q
    . exact p

theorem ex0 : P ∧ Q ∧ R → R ∧ P ∧ Q := by
  intro pqr
  cases pqr with
  | intro p qr =>
    cases qr with
    | intro q r =>
      constructor
      . exact r
      . constructor
        . exact p
        . exact q

theorem ex1 : P ∨ Q ∨ R → R ∨ P ∨ Q := by
  intro pqr
  cases pqr with
  | inl p =>
    right
    left
    exact p
  | inr qr =>
    cases qr with
    | inl q =>
      right
      right
      exact q
    | inr r =>
      left
      exact r

theorem ex2 : (P → Q) ∧ (P → R) ↔ P → Q ∧ R := by
  sorry

theorem ex3 : (P → R) ∧ (Q → R) ↔ P ∨ Q → R := by
  sorry

theorem ex4 : P → True := by
  intro p
  constructor

theorem ex5 : False → P := by
  intro f
  cases f

theorem e6 : (P → Q) → (Q → R) → (P → R) := by
  intro p2q q2r p
  apply q2r
  apply p2q
  exact p
