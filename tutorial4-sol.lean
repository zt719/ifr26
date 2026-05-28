/- COMP2065 (IFR) - Tutorial 4 -/

/- More on Predicate Logic & Equality -/

variable (A B : Type)
variable (P Q : Prop)
variable (PP QQ : A → Prop)
variable (R : A → B → Prop)

theorem ex0 : ∀ x y : A, x = y → PP x → PP y := by
  intro x y eq px
  rw [← eq]
  assumption

theorem ex1 : ∀ x₁ x₂ : A, ∀ y₁ y₂ : B, x₁ = x₂ → y₁ = y₂ → R x₁ y₁ → R x₂ y₂ := by
  intro x1 x2 y1 y2 eqx eqy rxy
  rw [← eqx, ← eqy]
  assumption

theorem ex2 : (∃ _ : A, true) → (∀ x : A, PP x) → ∃ x : A, PP x := by
  intro xtrue h
  cases xtrue with
  | intro x _ =>
    constructor
    apply h
    exact x

theorem ex3 : (∀ x : A, PP x) → (a : A) → PP a := by
  intro f a
  apply f

theorem ex4 : (∀ x : A , PP x ∧ QQ x) ↔ (∀ x : A, PP x) ∧ (∀ x : A, QQ x) := by
  constructor
  . intro h
    constructor
    . intro x
      have pxqx : PP x ∧ QQ x := by
        apply h
      cases pxqx with
      | intro px qx =>
        assumption
    . intro x
      have pxqx : PP x ∧ QQ x := by
        apply h
      cases pxqx with
      | intro px qx =>
        assumption
  . intro h x
    cases h with
    | intro f g =>
      constructor
      . apply f
      . apply g


theorem ex5 : (∃ x : A, PP x ∨  QQ x) ↔ (∃ x : A, PP x) ∨ (∃ x : A, QQ x) := by
  constructor
  . intro h
    cases h with
    | intro x pq =>
      cases pq with
      | inl p =>
        left
        exists x
      | inr q =>
        right
        exists x
  . intro h
    cases h with
    | inl xp =>
      cases xp with
      | intro x p =>
        constructor
        left
        exact p
    | inr xq =>
      cases xq with
      | intro x q =>
        constructor
        right
        exact q

axiom Person : Type
axiom Male : Person -> Prop
axiom Female : Person -> Prop
axiom Parent : Person -> Person -> Prop
axiom Married : Person -> Person -> Prop
axiom Sibling : Person -> Person -> Prop

-- x is the sister of y
def Sister (x y : Person) : Prop
  := Sibling x y ∧ Female x

-- x has a brother
def hasBrother (x : Person) : Prop
  := ∃ b : Person, Sibling x b ∧ Male b

-- x has an uncle
def hasUncle (x : Person) : Prop
  := ∃ p : Person, Parent p x ∧ hasBrother p

-- no one has a sibling who is their parent
def weird : Prop
  := ¬ ∃ x : Person, ∃ y : Person, Sibling x y ∧ Parent y x

-- everybody has exactly two parents
def twoparents : Prop
  := ∀ x : Person, ∃ f m : Person, Parent f x ∧ Parent m x
  ∧ f ≠ m ∧ ∀ p : Person, p = f ∨ p = m

/- (Classical) challange -/

open Classical

example : (∀ x y : Person, ¬Sibling x y ∨ ¬Parent y x) ↔ (∀ x y : Person, ¬(Sibling x y ∧ Parent y x)) := by
  sorry
