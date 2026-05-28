/- COMP2065 (IFR) - Tutorial 3 -/

/- Predicate Logic -/

variable (A B C : Type)

variable (P Q : A → Prop)

/- Quantifiers
--                    How to prove             How to use
-- universal (∀)      intro h                  apply h
-- existential (∃)    exists a / constructor   cases h with | intro x p => …
-/

theorem ex0 : (∀ x : A, P x) → ¬ (∃ x : A, ¬ P x) := by
  intro f xnpx
  cases xnpx with
  | intro x npx =>
    apply npx
    apply f

theorem ex1 : (∃ x : A, P x) → ¬ (∀ x : A, ¬ P x) := by
  intro xpx f
  cases xpx with
  | intro x px =>
    apply (f x)
    exact px

open Classical

#check byContradiction

example {P : Prop}: ¬ (¬ P) → P := by
  apply byContradiction

theorem ex2 : ¬ (∃ x : A, ¬ P x) → ∀ x : A, P x := by
  intro h x
  apply byContradiction
  intro npx
  apply h
  exists x

theorem ex3 : ¬ (∀ x : A, ¬ P x) → ∃ x : A, P x := by
  intro h
  apply byContradiction
  intro npx
  apply h
  intro x
  intro px
  apply npx
  exists x

/- Equality
--                   How to prove     How to use
-- equality (=)      rfl              rw [h] / rw [← h]
-/

theorem ex4 : ∀ x : A, x = x := by
  intro a
  rfl

theorem ex5 : ∀ x y : A, x = y → y = x := by
  intro x y eq
  rw [eq]

theorem ex6 : ∀ x y z : A, x = y → y = z → x = z := by
  intro x y z xy yz
  rw [xy]
  exact yz

/- Translate English into Predicate Logic -/

axiom Person : Type
axiom ReportsTo (x y : Person) : Prop

/- Two people are colleague if they have a common person to report to -/
def Colleague (x y : Person) : Prop :=
  ∃ z : Person, ReportsTo x z ∧ ReportsTo y z

/- Being colleague should be a symmetric relation -/
theorem symColleague (x y : Person) : Colleague x y → Colleague y x := by
  intro cxy
  cases cxy with
  | intro z h =>
    cases h with
    | intro rxz ryz =>
      constructor
      constructor
      . apply ryz
      . apply rxz

/- A person is the head of department if he is reported to by a person who is reported to by other person -/

def Head (x : Person) : Prop :=
  ∃ y : Person, ReportsTo y x ∧ ∃ z : Person, ReportsTo z y

/- Every person reports to some people or is reported to by some people -/

def Fact0 : Prop :=
  ∀ x : Person, (∃ y : Person, ReportsTo x y) ∨ (∃ y : Person, ReportsTo y x)
