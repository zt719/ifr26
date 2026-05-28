/- COMP2065 (IFR) - Tutorial 6 -/

namespace tutorial6

set_option pp.fieldNotation false

/- Natural numbers -/

inductive ℕ : Type
| zero : ℕ
| succ : ℕ → ℕ
open ℕ

#check rfl

/- Functions are defined by induction -/

def double : ℕ → ℕ
| zero => zero
| succ n => succ (succ (double n))

def add : ℕ → ℕ → ℕ
| m , zero => m
| m , succ n => succ (add m n)

/- Reasoning about computations (without dsimp) -/

theorem add_runit : ∀ n : ℕ, add n zero = n := by
  intro n
  calc
    add n zero
    _ = n := by rfl

theorem add_lunit : ∀ n : ℕ, add zero n = n := by
  intro n
  induction n with
  | zero =>
    calc
      add zero zero
      _ = zero := by rfl
  | succ n ih =>
    dsimp [add]
    rw [ih]

/- ex0: prove this lemma -/
theorem add_succ_is_succ_add : ∀ m n : ℕ , add (succ m) n = succ (add m n) := by
  intro m n
  induction n with
  | zero =>
    calc
      add (succ m) zero
      _ = succ m := by rfl
      _ = succ (add m zero) := by rfl
  | succ n ih =>
    calc
      add (succ m) (succ n)
      _ = succ (add (succ m) n) := by rfl
      _ = succ (succ (add m n)) := by rw [ih]
      _ = succ (add m (succ n)) := by rfl

/- ex1: define addition by induction over the second variable -/
def add' : ℕ → ℕ → ℕ
| zero , n => n
| succ m , n => succ (add' m n)

/- ex2: prove two definitions of additions are equivalent -/
theorem add_is_add' : ∀ m n : ℕ, add m n = add' m n := by
  intro m n
  induction m with
  | zero =>
    calc
      add zero n
      _ = n := by rw [add_lunit]
      _ = add' zero n := by rfl
  | succ m ih =>
    calc
      add (succ m) n
      _ = succ (add m n) := by rw [add_succ_is_succ_add]
      _ = succ (add' m n) := by rw [ih]
      _ = add' (succ m) n := by rfl

/- ex3: prove this lemma -/
theorem double_is_add : ∀ n : ℕ, double n = add n n := by
  intro n
  induction n with
  | zero =>
    rfl
  | succ n ih =>
    calc
      double (succ n)
      _ = succ (succ (double n)) := by rfl
      _ = succ (succ (add n n)) := by rw [ih]
      _ = succ (add (succ n) n) := by rw [add_succ_is_succ_add]
      _ = add (succ n) (succ n) := by rfl

def isEven : ℕ → Prop
| zero => True
| succ zero => False
| succ (succ n) => isEven n

/- ex4: prove this lemma -/
theorem double_is_even : ∀ n : ℕ, isEven (double n) := by
  intro n
  induction n with
  | zero =>
    dsimp [double, isEven]
  | succ n ih =>
    dsimp [double, isEven]
    assumption

/- Integer -/

inductive ℤ : Type
| nat : ℕ → ℤ  /- 0, 1, 2, 3, ... -/
| neg : ℕ → ℤ  /- -1, -2, -3, ...-/
open ℤ

/- ex5: define double for ℤ -/
def doubleℤ : ℤ → ℤ
| nat n => nat (double n)
| neg n => neg (succ (double n))

/- ex6: define succesor for ℤ -/
def succℤ : ℤ → ℤ
| nat n => nat (succ n)
| neg zero => nat zero
| neg (succ n) => neg n

/- ex7: prove this lemma -/
theorem double_succ_is_succ_succ_double : ∀ z : ℤ, doubleℤ (succℤ z) = succℤ (succℤ (doubleℤ z)) := by
  intro z
  induction z with
  | nat n =>
    calc
      doubleℤ (succℤ (nat n))
      _ = doubleℤ (nat (succ n)) := by rfl
      _ = nat (double (succ n)) := by rfl
      _ = nat (succ (succ (double n))) := by rfl
      _ = succℤ (nat (succ (double n))) := by rfl
      _ = succℤ (succℤ (nat (double n))) := by rfl
      _ = succℤ (succℤ (doubleℤ (nat n))) := by rfl
  | neg n =>
    induction n with
    | zero =>
      calc
        doubleℤ (succℤ (neg zero))
        _ = doubleℤ (nat zero) := by rfl
        _ = nat (double zero) := by rfl
        _ = nat zero := by rfl
        _ = succℤ (neg zero) := by rfl
        _ = succℤ (succℤ (neg (succ zero))) := by rfl
        _ = succℤ (succℤ (neg (succ (double zero)))) := by rfl
        _ = succℤ (succℤ (doubleℤ (neg zero))) := by rfl
    | succ n ih =>
      calc
        doubleℤ (succℤ (neg (succ n)))
        _ = doubleℤ (neg n) := by rfl
        _ = neg (succ (double n)) := by rfl
        _ = succℤ (neg (succ (succ (double n)))) := by rfl
        _ = succℤ (neg (double (succ n))) := by rfl
        _ = succℤ (succℤ (neg (succ (double (succ n))))) := by rfl
        _ = succℤ (succℤ (doubleℤ (neg (succ n)))) := by rfl
