# Erdős #524: lower envelope

## Statement

Let

```text
f_n(x) = sum_{k=0}^n epsilon_k x^k
```

with iid Rademacher coefficients. Let

```text
||f_n||_infty = sup_{x in [-1, 1]} |f_n(x)|.
```

Let

```text
Y_t = int_0^1 e^{-s t} dB_s
F(delta) = P( sup_{t >= 0} |Y_t| <= delta ).
```

The Letwin-Sawhney theorem gives

```text
liminf_{n -> infinity}
  ||f_n||_infty / (sqrt n * F^{-1}((log n)^(-1/2))) = 1
```

almost surely.

Their small-ball asymptotic is

```text
log F(delta)
  = -(2 / (3 pi^2)) * log^3(1 / delta)
    + o(log^3(1 / delta)).
```

Solving `F(delta) = (log n)^(-1/2)` gives

```text
F^{-1}((log n)^(-1/2))
  = exp(
      - (3 pi^2 / 4)^(1/3) * (log log n)^(1/3)
      + o((log log n)^(1/3))
    ).
```

Hence the lower-envelope form is

```text
liminf_{n -> infinity}
  log(||f_n||_infty / sqrt n) / (log log n)^(1/3)
  = - (3 pi^2 / 4)^(1/3)
```

almost surely.

Equivalently, if

```text
C = (3 pi^2 / 4)^(1/3),       L_n = (log log n)^(1/3),
```

then for every `eta > 0`, almost surely:

```text
||f_n||_infty >= sqrt n * exp(-(C + eta) L_n)
```

for all sufficiently large `n`, and

```text
||f_n||_infty <= sqrt n * exp(-(C - eta) L_n)
```

for infinitely many `n`. The first display is the "lower bound" half: the
polynomial cannot be smaller than the Letwin-Sawhney scale eventually.

For the original binary-digit polynomial

```text
P_n^t(x) = sum_{k=1}^n (-1)^{epsilon_k(t)} x^k,
M_n(t)  = sup_{x in [-1, 1]} |P_n^t(x)|,
```

the same conclusion holds for Lebesgue-a.e. `t`:

```text
liminf_{n -> infinity}
  log(M_n(t) / sqrt n) / (log log n)^(1/3)
  = - (3 pi^2 / 4)^(1/3).
```

## Translation from the manuscript indexing

The manuscript uses zero-indexed polynomials. Our problem statement uses the
one-indexed binary digits. If

```text
f_n(x) = a_0 + sum_{k=1}^n a_k x^k
P_n(x) =       sum_{k=1}^n a_k x^k,
```

then pointwise

```text
|P_n(x)| <= |f_n(x)| + |a_0|,
|f_n(x)| <= |P_n(x)| + |a_0|.
```

For Littlewood coefficients, `|a_0| = 1`, so

```text
| ||f_n||_infty - ||P_n||_infty | <= 1.
```

The lower-envelope scale still tends to infinity:

```text
sqrt n * exp(-C (log log n)^(1/3) + o((log log n)^(1/3))) -> infinity.
```

Therefore adding or deleting the constant term changes the norm by a relative
`1 + o(1)` factor and changes

```text
log(||f_n||_infty / sqrt n)
```

by `o(1)`, which is negligible after division by `(log log n)^(1/3)`.

The checked Lean file `Erdos/Problem524/LowerEnvelope.lean` formalises this
pointwise bridge:

```text
zeroIndexedPoly_eq_const_add_poly
abs_poly_le_abs_zeroIndexedPoly_add_const
abs_zeroIndexedPoly_le_abs_poly_add_const
```

## Proof architecture from Letwin-Sawhney

The lower-envelope result is not a consequence of the Abel/LIL domination used
for the upper envelope. It needs a local endpoint analysis and sharp Gaussian
small-ball estimates.

1. Localise near `x = +/-1` by writing `x = +/- exp(-t / n)`.

2. Use KMT coupling and even/odd splitting to compare the endpoint profiles to
   two independent copies of the Gaussian process

   ```text
   Y_t = int_0^1 e^{-s t} dB_s.
   ```

3. Reduce the lower envelope of `||f_n||_infty` to the small-ball probability

   ```text
   F(delta) = P(sup_{t >= 0} |Y_t| <= delta).
   ```

4. Transform the process via

   ```text
   Z_t = e^{t/2} Y_{e^t},
   ```

   and compare it to the stationary Gaussian process with covariance

   ```text
   K(s - t) = (1/2) sech((s - t) / 2).
   ```

5. Compare the `L^infty` small ball to a weighted `L^2` small ball

   ```text
   int_0^infty e^{-t} X_t^2 dt <= delta^2.
   ```

6. Estimate the eigenvalue counting function of the covariance operator:

   ```text
   Lambda(tau, T)
     = (1 / (2 pi^2)) log^2(1 / tau)
       + O(log^(3/2)(1 / tau) sqrt(log log(1 / tau))).
   ```

   This yields the sharp small-ball asymptotic

   ```text
   log F(delta)
     = -(2 / (3 pi^2)) log^3(1 / delta)
       + o(log^3(1 / delta)).
   ```

7. Use dyadic block and Borel-Cantelli arguments. The `liminf >= 1` part in
   the `F^{-1}` normalization comes from a geometric mesh and summability of
   bad small-ball events. The `liminf <= 1` part comes from splitting

   ```text
   f_{N_{j+1}}(x) = f_{N_j}(x) + x^{N_j + 1} g_j(x),
   ```

   where the fresh block `g_j` is independent and hits the small-ball event
   infinitely often.

## Formalisation boundary

This is mathematically formal, but unlike the Abel/LIL upper envelope it is not
Lean-ready at the current project level. A full formalisation would need
substantial probability and analysis infrastructure:

- Brownian motion and stochastic integrals of deterministic kernels.
- Gaussian process comparison, including correlation and B-inequality tools.
- KMT-type strong approximation.
- Small-ball asymptotics for the transformed Gaussian process.
- Spectral asymptotics for the relevant compact covariance operators.
- Borel-Cantelli block independence machinery.
- The binary-expansion pushforward from Lebesgue measure to fair-coin product
  measure.

The practical Lean strategy is therefore to keep the deterministic indexing
bridge checked, and treat the Letwin-Sawhney lower-envelope theorem as a
black-box imported theorem until that analytic probability infrastructure
exists.
