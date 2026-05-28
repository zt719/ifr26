/- COMP2065 (IFR) - Tutorial 5 -/

namespace tutorial5

/- (Finite) Inductive Types & Functions -/

inductive Empty : Type

inductive Unit : Type
| unit : Unit

inductive Bool' : Type
| false' : Bool'
| true' : Bool'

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
  . intro _
    contradiction
  . intro z
    -- cases z with
    -- | false =>
    --   right
    --   rfl
    -- | true =>
    --   left
    --   rfl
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
theorem ex3 : True /- TODO -/ := by
  sorry

/- Relating Boolean and Propositions -/

def isTrue : Bool → Prop
| b => b = true

/- Tactic : dsimp [...], dsimp [...] at ... -/

example : ∀ b : Bool, isTrue (true || b) := by
  intro b
  dsimp [or, isTrue]

theorem ex4 : ∀ b : Bool, ¬ isTrue (false && b) := by
  intro b h
  dsimp [and, isTrue] at h
  contradiction

theorem ex5 : ∀ b : Bool, isTrue (b || ! b) := by
  sorry

theorem ex6 : ∀ x y : Bool, isTrue (eq x y) ∨ ¬ isTrue (eq x y) := by
  sorry

theorem not_ok : ∀ b : Bool, isTrue (! b) ↔ ¬ isTrue b := by
  intro b
  constructor
  . intro tnb tb
    cases b
    . dsimp [isTrue] at tb
      contradiction
    . dsimp [not, isTrue] at tnb
      contradiction
  . intro ntb
    cases b
    . dsimp [not, isTrue]
    . dsimp [isTrue] at ntb
      contradiction

theorem or_ok : ∀ b c : Bool, isTrue (b || c) ↔ isTrue b ∨ isTrue c := by
  sorry
