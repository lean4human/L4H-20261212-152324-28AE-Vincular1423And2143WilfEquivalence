import Mathlib

def containsVincular1423 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b c d : Fin n,
    a < b ∧ b < c ∧ c < d ∧ b.val = a.val + 1 ∧
      π a < π c ∧ π c < π d ∧ π d < π b

def containsVincular2143 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ a b c d : Fin n,
    a < b ∧ b < c ∧ c < d ∧ c.val = b.val + 1 ∧
      π b < π a ∧ π a < π d ∧ π d < π c

def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    Nat.card {π : Equiv.Perm (Fin n) // ¬ containsVincular1423 π} =
      Nat.card {π : Equiv.Perm (Fin n) // ¬ containsVincular2143 π}
