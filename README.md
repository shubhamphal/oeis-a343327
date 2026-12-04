# oeis-a343327

Lean 4 / Mathlib formalization proving David James Sycamore's natural prime
ordering conjecture (April 12, 2021) for [OEIS A343327](https://oeis.org/A343327),
defined by `a(1) = 1` and `a(n + 1) = d(a(n)) * #{1 <= k <= n : d(a(k)) = d(a(n))}`
where `d(m)` is the number of positive divisors of `m`, together with global
surjectivity onto all positive integers, exact fiber multiplicities, two-sided
exponential bounds on prime occurrence indices, strict monotonicity of first
power-of-two occurrence indices, and the power-of-two prime-predecessor law for
`p in {3, 5, 7}` and all primes `p >= 250000`.

## Main results

Writing `primeIndex p = sInf {i >= 4 : a(i) = p}` and
`firstTwoPow e = sInf {n >= 1 : a(n) = 2^e}`, the module `OeisA343327.lean`
proves:

1. `divisor_fourth_pow_le` and `two_pow_occurs_before_threshold`: for all
   `n >= 1`, `25025 * d(n)^4 <= 127401984 * n` (attained at `n = 21621600`), and
   for all `m >= 10` and `n >= 1` with `a(n) >= ceil(2^(4m) / 5091)`, the value
   `2^(m - 1)` appears at some index `1 <= k < n`.
2. `primes_strictly_increasing`, `existsUnique_prime_occurrence`, and
   `nth_prime_occurrence_eq_nth_prime`: for all `4 <= i < j` with `a(i)` and
   `a(j)` prime, `a(i) < a(j)`; every prime `p` occurs at a unique index
   `i >= 4`; and the `k`-th prime term from index `4` onward equals the `k`-th
   prime number.
3. `odd_prime_flanking_and_bounds` and `firstTwoPow_spec_and_strictMono`: for
   every odd prime `p`, `a(primeIndex p - 1) = q^(p - 1)` for a prime `q`,
   `a(primeIndex p + 1)` is even and composite, `2^((p - 3) / 2) < primeIndex p`,
   and `primeIndex p <= p * 2^(4p - 12)` for `p >= 11`; moreover every `2^e`
   occurs and `firstTwoPow` is strictly increasing on all of `Nat`.
4. `divisor_count_fiber_infinite`, `surjective_pos`, and `multiplicity_eq`:
   every divisor-count fiber `d >= 2` is infinite, every `m >= 1` appears in the
   sequence, and `#{n >= 1 : a(n) = m}` equals `2` for `m in {1, 2}` and
   `d(m) - 1` for every `m >= 3`.
5. `prime_predecessor_two_or_three_pow` and `prime_predecessor_eq_two_pow`: for
   every prime `p >= 59`, `a(primeIndex p - 1)` is `2^(p - 1)` or `3^(p - 1)`,
   and for `p in {3, 5, 7}` and every prime `p >= 250000`,
   `a(primeIndex p - 1) = 2^(p - 1)` and `primeIndex p - 1 = firstTwoPow (p - 1)`.

All exported theorems depend only on `propext`, `Classical.choice`, and
`Quot.sound`.

## Repository layout

- `OeisA343327.lean` - self-contained definitions and proofs (3,079 lines).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/oeis_a343327.tex` and `paper/oeis_a343327.pdf` - mathematical
  exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
