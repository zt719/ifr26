/- COMP2065 (IFR) - Tutorial 1 -/

variable {P Q R : Prop}

/-                     How to prove.  How to use
-- implication : →.    intro h        apply h
-- conjunction : ∧. 	 constructor    cases h with | intro p q => …
-- disjunction : ∨.    left / right   cases h with | inl p => … | inr q => …
-- false : False       --             cases h
-- true : True         constructor    --
-/

/-
-- equivalence : ↔
-- P ↔ Q := P → Q ∧ Q → P
-- negation : ¬
-- ¬ P := P → False
-/

theorem ex0 : P ∧ (Q ∧ R) → R ∧ P ∧ Q := by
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

theorem ex1 : P ∨ (Q ∨ R) → R ∨ (P ∨ Q) := by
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
  constructor
  . intro p2qp2r p
    cases p2qp2r with
    | intro p2q p2r =>
      constructor
      . apply p2q
        exact p
      . apply p2r
        exact p
  . intro p2qr
    constructor
    . intro p
      have qr : Q ∧ R := by
        apply p2qr
        exact p
      cases qr with
      | intro q r =>
        exact q
    . intro p
      have qr : Q ∧ R := by
        apply p2qr
        exact p
      cases qr with
      | intro q r =>
        exact r

theorem ex3 : (P → R) ∧ (Q → R) ↔ P ∨ Q → R := by
  constructor
  . intro p2rq2r porq
    cases p2rq2r with
    | intro p2r q2r =>
      cases porq with
      | inl p =>
        apply p2r
        exact p
      | inr q =>
        apply q2r
        exact q
  . intro porq2r
    constructor
    . intro p
      apply porq2r
      left
      exact p
    . intro q
      apply porq2r
      right
      exact q

theorem ex4 : P → True := by
  intro p
  constructor

theorem ex5 : False → P := by
  intro f
  cases f
