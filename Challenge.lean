module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum.Prime

/-!
# Challenge statements for OEIS A343327

Definitions and theorem statements for kernel-level verification against `Solution.lean`.
-/

@[expose] public section

namespace OeisA343327

/-- One-step transition of OEIS A343327 on a reverse-chronological prefix list `l`:
`d(a(n))` times the number of terms of `l` having divisor count `d(a(n))`. -/
def next (l : List ℕ) : ℕ :=
  let t := (l.headD 0).divisors.card
  t * (l.filter fun x => x.divisors.card = t).length

/-- Reverse-chronological prefix list `terms n = [a(n + 1), ..., a(1)]` of OEIS A343327. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n

/-- The 1-indexed sequence OEIS A343327, with convention `a 0 = 0`. -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

/-- The unique index `i ≥ 4` at which a prime `p` occurs in OEIS A343327. -/
noncomputable def primeIndex (p : ℕ) : ℕ := sInf {i : ℕ | 4 ≤ i ∧ a i = p}

/-- The least index `n ≥ 1` at which `2 ^ e` occurs in OEIS A343327. -/
noncomputable def firstTwoPow (e : ℕ) : ℕ := sInf {n : ℕ | 1 ≤ n ∧ a n = 2 ^ e}

/-- Sharp multiplicative fourth-moment bound on the divisor function: for every `n ≥ 1`,
`25025 * d(n) ^ 4 ≤ 127401984 * n` (attained at `n = 21621600 = 2^5 * 3^3 * 5^2 * 7 * 11 * 13`). -/
theorem divisor_fourth_pow_le (n : ℕ) (hn : 1 ≤ n) :
    25025 * n.divisors.card ^ 4 ≤ 127401984 * n := by
  sorry

/-- Master power-of-two cascade: for every `m ≥ 10` and `n ≥ 1`, once `a n` reaches
`⌈2 ^ (4 * m) / 5091⌉`, the power of two `2 ^ (m - 1)` has already appeared strictly before
index `n`. -/
theorem two_pow_occurs_before_threshold (m n : ℕ) (hm : 10 ≤ m) (hn : 1 ≤ n)
    (hbig : (2 ^ (4 * m) + 5090) / 5091 ≤ a n) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = 2 ^ (m - 1) := by
  sorry

/-- Main theorem (Sycamore's conjecture on OEIS A343327): from index `4` onward (after the first
occurrence `a 3 = 2`), the prime terms of OEIS A343327 appear in strictly increasing order. -/
theorem primes_strictly_increasing :
    ∀ i j : ℕ, 4 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

/-- Every prime `p` occurs at a unique index `i ≥ 4` in OEIS A343327, namely `primeIndex p`. -/
theorem existsUnique_prime_occurrence (p : ℕ) (hp : p.Prime) :
    4 ≤ primeIndex p ∧ a (primeIndex p) = p ∧
      ∀ i : ℕ, 4 ≤ i → a i = p → i = primeIndex p := by
  sorry

/-- Canonical order isomorphism between the prime occurrences `{i ≥ 4 : (a i).Prime}` and the
prime numbers: the `k`-th prime term of OEIS A343327 from index `4` onward equals the `k`-th
prime number. -/
theorem nth_prime_occurrence_eq_nth_prime (k : ℕ) :
    a (Nat.nth (fun i : ℕ => 4 ≤ i ∧ (a i).Prime) k) = Nat.nth Nat.Prime k := by
  sorry

/-- Composite flanking and explicit effective two-sided exponential bounds on `primeIndex p` for
every odd prime `p`: `a (primeIndex p - 1) = q ^ (p - 1)` for a prime `q`, `a (primeIndex p + 1)`
is an even composite integer, `2 ^ ((p - 3) / 2) < primeIndex p`, and for every prime `p ≥ 11`,
`primeIndex p ≤ p * 2 ^ (4 * p - 12)`. -/
theorem odd_prime_flanking_and_bounds (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ q : ℕ, q.Prime ∧ a (primeIndex p - 1) = q ^ (p - 1)) ∧
      Even (a (primeIndex p + 1)) ∧ ¬ (a (primeIndex p + 1)).Prime ∧
      2 ^ ((p - 3) / 2) < primeIndex p ∧
      (11 ≤ p → primeIndex p ≤ p * 2 ^ (4 * p - 12)) := by
  sorry

/-- Every power of two `2 ^ e` occurs in OEIS A343327, `firstTwoPow e` is its least occurrence
index, and `firstTwoPow : ℕ → ℕ` is unconditionally strictly increasing on all of `ℕ`. -/
theorem firstTwoPow_spec_and_strictMono :
    (∀ e : ℕ, 1 ≤ firstTwoPow e ∧ a (firstTwoPow e) = 2 ^ e ∧
      ∀ k : ℕ, 1 ≤ k → k < firstTwoPow e → a k ≠ 2 ^ e) ∧
    StrictMono firstTwoPow := by
  sorry

/-- Every divisor-count fiber `{n ≥ 1 : d(a(n)) = d}` with `d ≥ 2` is infinite. -/
theorem divisor_count_fiber_infinite (d : ℕ) (hd : 2 ≤ d) :
    {n : ℕ | 1 ≤ n ∧ (a n).divisors.card = d}.Infinite := by
  sorry

/-- Global surjectivity: every positive integer appears at least once in OEIS A343327. -/
theorem surjective_pos (m : ℕ) (hm : 1 ≤ m) : ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

/-- Exact closed-form multiplicity law for OEIS A343327: `1` and `2` each occur twice (at
`{1, 2}` and `{3, 4}` respectively), whereas every integer `m ≥ 3` occurs with finite multiplicity
`d(m) - 1`. -/
theorem multiplicity_eq (m : ℕ) (hm : 1 ≤ m) :
    {n : ℕ | 1 ≤ n ∧ a n = m}.ncard = if m ≤ 2 then 2 else m.divisors.card - 1 := by
  sorry

/-- For every prime `p ≥ 59`, no prime power `q ^ (p - 1)` with `q ≥ 5` can precede the first
occurrence of `2 ^ (p - 1)`; hence `a (primeIndex p - 1)` equals `2 ^ (p - 1)` or
`3 ^ (p - 1)`. -/
theorem prime_predecessor_two_or_three_pow (p : ℕ) (hp : p.Prime) (hp59 : 59 ≤ p) :
    a (primeIndex p - 1) = 2 ^ (p - 1) ∨ a (primeIndex p - 1) = 3 ^ (p - 1) := by
  sorry

/-- Sycamore's predecessor law: for `p ∈ {3, 5, 7}` and for every prime `p ≥ 250000`, the term
immediately preceding `a (primeIndex p) = p` is `2 ^ (p - 1)`, and `primeIndex p - 1` equals its
first occurrence `firstTwoPow (p - 1)`. -/
theorem prime_predecessor_eq_two_pow (p : ℕ) (hp : p.Prime)
    (h : p = 3 ∨ p = 5 ∨ p = 7 ∨ 250000 ≤ p) :
    a (primeIndex p - 1) = 2 ^ (p - 1) ∧ primeIndex p - 1 = firstTwoPow (p - 1) := by
  sorry

end OeisA343327

end
