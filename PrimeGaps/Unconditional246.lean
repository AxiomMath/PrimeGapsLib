/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Jonas Whidden
-/

import BombieriVinogradov.Assembly.PrimeCountingConversion.Main
import PrimeGaps.Bounded246

/-! # Unconditional Prime Gaps Bounded by 246

This file combines the formalized Bombieri--Vinogradov theorem with the
conditional bounded-gap result to remove the final analytic hypothesis.
-/

set_option autoImplicit false

/-- The Bombieri--Vinogradov theorem in the exact form consumed by PrimeGapsLib. -/
theorem bombieriVinogradov : BombieriVinogradov :=
  BombieriVinogradov.PrimeCountingConversion.weighted_to_prime_counting

/-- Infinitely many consecutive prime gaps are at most 246. -/
theorem frequently_prime_gap_le_246 :
    ∃ᶠ m in Filter.atTop, Nat.nth Nat.Prime (m + 1) - Nat.nth Nat.Prime m ≤ 246 :=
  bombieriVinogradov_implies_frequently_prime_gap_le_246 bombieriVinogradov

/-- Above every threshold there are two primes at distance at most 246. -/
theorem prime_gap_le_246 :
    ∀ n₀ : ℕ, ∃ p q : ℕ, n₀ ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ q ≤ p + 246 :=
  bombieriVinogradov_implies_prime_gap_le_246 bombieriVinogradov

/-- Arbitrarily far out, two successive entries in the prime enumeration differ by at most 246. -/
theorem nth_prime_gap_le_246 :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, (n + 1).nth Nat.Prime ≤ n.nth Nat.Prime + 246 :=
  bombieriVinogradov_implies_nth_prime_gap_le_246 bombieriVinogradov
