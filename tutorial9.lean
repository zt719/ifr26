namespace tutorial9

set_option pp.fieldNotation false

inductive ℕ : Type where
| zero : ℕ
| succ : ℕ → ℕ
open ℕ

def add : ℕ → ℕ → ℕ
| m , zero => m
| m , succ n => succ (add m n)

def double : ℕ → ℕ
| zero => zero
| succ n => succ (succ (double n))

def half : ℕ → ℕ
| zero => zero
| succ zero => zero
| succ (succ n) => succ (half n)

def GE : ℕ → ℕ → Prop
| m , n => ∃ k, m = add n k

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
