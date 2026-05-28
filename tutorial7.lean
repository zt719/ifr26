/- COMP2065 (IFR) - Tutorial 7 -/

namespace tutorial7

set_option pp.fieldNotation false

/- Ordering -/

inductive ℕ : Type
| zero : ℕ
| succ : ℕ → ℕ
open ℕ

def add : ℕ → ℕ → ℕ
| m , zero => m
| m , succ n => succ (add m n)

def LE : ℕ → ℕ → Prop
| m , n => ∃ k : ℕ , add k m = n

/- Maybe you want to use these lemmas -/
axiom add_zero : ∀ n : ℕ, add zero n = n
axiom add_succ : ∀ m n : ℕ , add (succ m) n = succ (add m n)
axiom add_assoc : ∀ k m n : ℕ, add (add k m) n = add k (add m n)

/- ex0 : LE is reflexive -/
theorem le_refl : ∀ n : ℕ, LE n n := by
  intro n
  apply Exists.intro zero
  calc
    add zero n
    _ = n := by rw [add_zero]

/- ex1 : LE is transitive -/
theorem le_trans : ∀ k m n : ℕ, LE k m → LE m n → LE k n := by
  intro k m n le_k_m le_m_n
  cases le_k_m with
  | intro l add_l_k_eq_m =>
    cases le_m_n with
    | intro r add_r_m_eq_n =>
      apply Exists.intro (add r l)
      calc
        add (add r l) k
        _ = add r (add l k) := by rw [add_assoc]
        _ = add r m := by rw [add_l_k_eq_m]
        _ = n := by rw [add_r_m_eq_n]

/- ex2 : prove this lemma -/
theorem le_zero : ∀ n : ℕ, LE zero n := by
  sorry

/- ex3 : prove this lemma -/
theorem le_succ : ∀ m n : ℕ, LE m n → LE (succ m) (succ n) := by
  sorry

/- Decidaibility -/

def eq_ℕ : ℕ → ℕ → Bool
| zero , zero => true
| zero , succ _ => false
| succ _ , zero => false
| succ m , succ n => eq_ℕ m n

theorem refl_eq_ℕ : ∀ n : ℕ, eq_ℕ n n = true := by
intro n
induction n with
| zero => rfl
| succ n ih => calc
    eq_ℕ (succ n) (succ n)
    _ = eq_ℕ n n := by rfl
    _ = true := by rw [ih]

theorem equal2eq : ∀ m n : ℕ, m = n → eq_ℕ m n = true := by
intro m n mn
calc
  eq_ℕ m n
  _ = eq_ℕ m m := by rw [mn]
  _ = true := by rw [refl_eq_ℕ]

theorem eq2equal : ∀ m n : ℕ, eq_ℕ m n = true → m = n := by
intro m
induction m with
| zero =>
    intro n mn
    cases n with
    | zero => rfl
    | succ n' => cases mn
| succ m' ih =>
    intro n mn
    cases n with
    | zero => cases mn
    | succ n' =>
        have h : m' = n' := by
          apply ih
          calc
            eq_ℕ m' n'
            _ = eq_ℕ (succ m') (succ n') := by rfl
            _ = true := by rw [mn]
        rw [h]

/- ex4 : prove the injectivity of succ without using 'injection' and 'change' -/
theorem succ_inj : ∀ m n, succ m = succ n → m = n := by
  sorry

/- ex5 : define a function that decides inequalities of ℕ -/
def ineq : ℕ → ℕ → Bool :=
  sorry

/- ex6 : inequality is irrefexive -/
theorem ineq_irefl : ∀ m : ℕ, ineq m m = false := by
  sorry

/- ex7 : prove the soundness of inequality -/
theorem ineq_sound : ∀ m n, ineq m n = true → m ≠ n := by
  intro m n h k
  rw [k] at h
  rw [ineq_irefl] at h
  cases h

/- ex8 : prove the completeness of inequality -/
theorem ineq_complete : ∀ m n, m ≠ n → ineq m n = true := by
  sorry
