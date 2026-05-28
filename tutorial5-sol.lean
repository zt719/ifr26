/- COMP2065 (IFR) - Tutorial 5 -/

namespace tutorial5

/- (Finite) Inductive Types & Functions -/

inductive Empty : Type

inductive Unit : Type
| unit : Unit

inductive Bool' : Type
| true' : Bool'
| false' : Bool'

def not' : Bool → Bool
| true => false
| false => true

def and' : Bool → Bool → Bool
| true , b => b
| false, _ => false

def or' : Bool → Bool → Bool
| true , _ => true
| false , b => b

/- Tactic : contradiction -/

example : true ≠ false := by
  intro h
  contradiction

/- ex0 : define 'eq' on Bool -/
def eq : Bool → Bool → Bool
| true , true => true
| true , false => false
| false , true => false
| false , false => true

/- ex1 : finish the proof using 'apply Exists.intro ...' , instead of 'exists' -/
theorem ex1 : ∃ x y : Bool, x ≠ y ∧ ∀ z : Bool, x = z ∨ y = z := by
  apply Exists.intro true
  apply Exists.intro false
  constructor
  . intro tf
    cases tf
  . intro z
    cases z
    . right
      rfl
    . left
      rfl

/- ex2 : define an inductive type with exactly 3 terms -/
inductive Colour : Type
| red : Colour
| blue : Colour
| yellow : Colour
open Colour

/- ex3 : state that this type has exactly 3 terms -/
theorem ex3 : ∃ x y z : Colour, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ w : Colour, w = x ∨ w = y ∨ w = z := by
  apply Exists.intro red
  apply Exists.intro blue
  apply Exists.intro yellow
  constructor
  . intro _
    contradiction
  . constructor
    . intro _
      contradiction
    . constructor
      . intro _
        contradiction
      . intro w
        cases w
        . left
          rfl
        . right
          left
          rfl
        . right
          right
          rfl

/- Relating Boolean and Propositions -/

def isTrue : Bool → Prop
| b => b = true

/- Tactic : dsimp [...], dsimp [...] at ... -/

example : ∀ b : Bool, isTrue (true || b) := by
  intro b
  dsimp [or]
  dsimp [isTrue]

theorem ex4 : ∀ b : Bool, ¬ isTrue (false && b) := by
  intro b h
  dsimp [and, isTrue] at h
  contradiction

theorem ex5 : ∀ b : Bool, isTrue (b || ! b) := by
  intro b
  cases b
  . dsimp [not, or, isTrue]
  . dsimp [or, isTrue]

theorem ex6 : ∀ x y : Bool, isTrue (eq x y) ∨ ¬ isTrue (eq x y) := by
  intro x y
  cases (eq x y)
  . right
    intro h
    dsimp [isTrue] at h
    contradiction
  . left
    dsimp [isTrue]

theorem not_ok : ∀ b : Bool, isTrue (! b) ↔ ¬ isTrue b := by
  intro b
  constructor
  . intro h tb
    cases b
    . dsimp [isTrue] at tb
      contradiction
    . dsimp [not, isTrue] at h
      contradiction
  . intro ntb
    cases b
    . dsimp [not, isTrue]
    . dsimp [not, isTrue]
      contradiction

theorem or_ok : ∀ b c : Bool, isTrue (b || c) ↔ isTrue b ∨ isTrue c := by
  intro b c
  constructor
  . intro tbc
    cases b
    . dsimp [or, isTrue] at tbc
      right
      rw [tbc]
      dsimp [isTrue]
    . left
      dsimp [isTrue]
  . intro tbtc
    cases tbtc with
    | inl tb =>
      dsimp [isTrue] at tb
      rw [tb]
      dsimp [or, isTrue]
    | inr tc =>
      dsimp [isTrue] at tc
      rw [tc]
      cases b
      . dsimp [or, isTrue]
      . dsimp [or, isTrue]
