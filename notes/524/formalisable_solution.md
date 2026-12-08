# Erdős #524: formalisable solution

## Answer

For Lebesgue-a.e. `t in (0, 1)`, with binary digits
`epsilon_k(t)` and Rademacher signs

```text
xi_k(t) = (-1) ^ epsilon_k(t),
```

the sharp upper-envelope statement is

```text
limsup_{n -> infinity}
  M_n(t) / sqrt(2 n log log n) = 1.
```

Thus the correct almost-sure LIL-scale order is

```text
M_n(t) ~ sqrt(n log log n) along the upper envelope,
```

with exact constant `sqrt 2` in the displayed normalization. On the coarser
power scale this is `M_n(t) = n^(1/2 + o(1))` for a.e. `t`.

## Deterministic core

For any real sequence `a_k`, define

```text
P_n(x) = sum_{k=1}^n a_k x^k
S_m    = sum_{k=1}^m a_k
T_m    = sum_{k=1}^m (-1)^k a_k.
```

The Abel identity used in the Lean development is the equivalent weighted
form

```text
P_n(x)
  = (1 - x) * sum_{m=1}^n S_m x^m + S_n x^(n+1).
```

For `0 <= x <= 1`, the weights are nonnegative and have total mass

```text
(1 - x) * sum_{m=1}^n x^m + x^(n+1) = x <= 1.
```

Hence, if `|S_m| <= B` for every `m <= n`, then

```text
|P_n(x)| <= B.
```

For `-1 <= x <= 0`, write `x = -y`, where `0 <= y <= 1`. Then

```text
P_n(-y) = sum_{k=1}^n ((-1)^k a_k) y^k,
```

so the same lemma gives `|P_n(x)| <= B` whenever `|T_m| <= B` for every
`m <= n`.

Therefore the deterministic domination is

```text
sup_{x in [-1, 1]} |P_n(x)|
  <= max( max_{m <= n} |S_m|, max_{m <= n} |T_m| ).
```

The reverse lower-bound input for the final sharp constant is just the endpoint
identity

```text
P_n(1) = S_n.
```

## Probabilistic layer

Apply the deterministic inequality with `a_k = xi_k(t)`. On the fair-coin
product space, `(S_m)` is a simple symmetric random walk, and `(T_m)` is also a
simple symmetric random walk because multiplying by the deterministic sign
`(-1)^k` preserves the Rademacher distribution and independence.

Using Hartman-Wintner LIL as a black box,

```text
limsup_{n -> infinity} |S_n| / sqrt(2 n log log n) = 1
limsup_{n -> infinity} |T_n| / sqrt(2 n log log n) = 1
```

almost surely. The standard maximal form follows from the ordinary LIL:

```text
limsup_{n -> infinity}
  max_{m <= n} |S_m| / sqrt(2 n log log n) = 1,
```

and similarly for `T_m`. The upper bound uses eventual monotonicity of
`sqrt(2 n log log n)` and the fact that finitely many early terms become
negligible after division by this normalizing sequence. The lower bound is
immediate from `max_{m <= n} |S_m| >= |S_n|`.

Combining this maximal LIL with the deterministic domination gives

```text
limsup_{n -> infinity}
  sup_{x in [-1, 1]} |P_n(x)| / sqrt(2 n log log n) <= 1.
```

The endpoint `x = 1` gives

```text
sup_{x in [-1, 1]} |P_n(x)| >= |P_n(1)| = |S_n|,
```

so the ordinary LIL gives the matching lower bound. Hence the limsup is exactly
`1`.

## Lean boundary

The deterministic layer is formalised in
`Erdos/Problem524/Basic.lean`. The main checked lemmas are:

```text
abel_identity
abel_weight_sum
abs_poly_le_of_partial_bound
poly_neg_eq_alternating_poly
abs_poly_le_of_alternating_partial_bound
abs_poly_le_of_two_partial_bounds
poly_one_eq_partialSum
poly_neg_one_eq_alternatingPartialSum
```

The remaining external ingredients for a full Lean theorem are:

1. Hartman-Wintner LIL for iid Rademacher sums.
2. The maximal-partial-sum corollary of the LIL.
3. Invariance of iid Rademacher sequences under deterministic sign changes.
4. The binary-digit map from `(0, 1)` with Lebesgue measure to fair-coin product
   measure, ignoring the countable dyadic-rational exceptional set.

