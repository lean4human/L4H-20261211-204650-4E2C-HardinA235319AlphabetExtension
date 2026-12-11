import Mathlib

def wishpool_target_prop : Prop :=
  let count : ℕ → ℕ → ℕ → ℕ → ℕ := fun M S n k =>
    Nat.card {a : Fin (n + 1) × Fin (k + 1) → Fin (M + 1) //
      ∀ (r : Fin n) (c : Fin k),
        Int.natAbs (((a (r.castSucc, c.castSucc)).val : ℤ) +
          ((a (r.succ, c.succ)).val : ℤ) -
          (((a (r.castSucc, c.succ)).val : ℤ) +
            ((a (r.succ, c.castSucc)).val : ℤ))) = S}
  ∀ (i n k : ℕ), 1 ≤ i → 1 ≤ n → 1 ≤ k →
    count (5 + i) (5 + 2 * i) n k = count 6 7 n k
