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
  sorry
