import Mathlib

def wishpool_target_prop : Prop :=
  let digitSum : ℕ → ℕ := fun k => (Nat.digits 10 k).sum
  let witnesses : ℕ → Set ℕ := fun n =>
    {k | 0 < k ∧ n ∣ digitSum k ∧ n ∣ digitSum (k ^ 2)}
  ∀ m n : ℕ, 0 < m → 0 < n → m % 9 = n % 9 →
    ∃ u v : ℕ,
      IsLeast (witnesses m) u ∧ IsLeast (witnesses n) v ∧
      digitSum u * n = digitSum v * m
