# /// script
# requires-python = ">=3.10"
# dependencies = ["mpmath", "numpy", "scipy"]
# ///
"""Nyström and tilted-path probes for Direction 4. Example commands in the memo.

spectrum diagonalizes and solves the saddle in arbitrary precision. The optional
CDF inversion and paths work in double precision
with an explicit Gram factor of the Cauchy kernel. All probabilities are for
the specified discretization. Output is JSON, one record per L.
"""

import argparse
import json
import math

import mpmath as mp
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import roots_legendre


def spectrum(args):
    mp.mp.dps = args.digits
    x, w = mp.gauss_quadrature(args.nodes, "legendre")
    end = mp.mpf(args.end)
    ex = [mp.exp((1 + t) * end / 2) for t in x]
    sw = [mp.sqrt(v * end / 2) for v in w]
    gram = mp.matrix(
        [[a * b / (s + t) for b, t in zip(sw, ex)] for a, s in zip(sw, ex)]
    )
    eig = list(reversed(mp.eigsy(gram, eigvals_only=True)))
    # Roundoff of eigsy is absolute on the scale of the largest eigenvalue.
    if eig[-1] < -mp.eps * args.nodes * eig[0]:
        raise ArithmeticError("increase digits for this Gram matrix")
    threshold = args.nodes * mp.eps * eig[0]
    return [v for v in eig if v > threshold]


def contour_factor(bands, center, tol):
    """Invert on the saddle contour, factoring out exp(r*delta²-D)."""
    end = 1.0
    while True:
        active = bands[end * bands >= 1]
        if active.size:
            bound = (
                2 * np.exp(-np.log(end * active).sum() / 2) / (math.pi * active.size)
            )
            if bound <= tol / 2:
                break
        end *= 2

    def integrand(t):
        scaled = t * bands
        modulus = np.exp(-np.log1p(scaled**2).sum() / 4) / math.hypot(1, t)
        phase = center * t - np.arctan(scaled).sum() / 2 - math.atan(t)
        return modulus * math.cos(phase) / math.pi

    # Split by an upper bound on angular speed for the oscillatory integrand.
    steps = math.ceil(end * (center + bands.sum() / 2 + 1) / math.pi)
    total = 0.0
    err = 0.0
    for j in range(steps):
        part, e = quad(
            integrand,
            end * j / steps,
            end * (j + 1) / steps,
            epsabs=tol / (2 * steps),
            epsrel=0,
        )
        total += part
        err += e
    if total <= bound + err:
        raise ArithmeticError("CDF correction unresolved at the requested tolerance")
    return total, bound + err


def spectral_saddle(args, eig, L):
    delta2 = mp.exp(-2 * L)

    def mean_ratio(s):
        p = 2 * mp.exp(s)
        return mp.fsum(v / (1 + p * v) for v in eig) / delta2 - 1

    if mean_ratio(-mp.inf) <= 0:
        raise ValueError("radius exceeds the untilted RMS")
    lo, hi = mp.mpf(-1), mp.mpf(1)
    while mean_ratio(lo) < 0:
        lo *= 2
    while mean_ratio(hi) > 0:
        hi *= 2
    while hi - lo > mp.eps ** mp.mpf("0.5") * max(1, abs(hi)):
        mid = (hi + lo) / 2
        if mean_ratio(mid) > 0:
            lo = mid
        else:
            hi = mid
    s = (hi + lo) / 2
    D = mp.fsum(mp.log1p(2 * mp.exp(s) * v) for v in eig) / 2
    rate = mp.exp(s) * delta2 - D
    leading_terms = (2 * L**3 / 3 + 2 * L**2 * mp.log(L)) / mp.pi**2
    result = {
        "eigenvalues": [mp.nstr(v, args.digits) for v in eig],
        "log_r": float(s),
        "saddle_log_bound": float(rate),
        "det_quadratic": float((D - s**3 / (12 * mp.pi**2)) / s**2),
        "saddle_quadratic": float((rate + leading_terms) / L**2),
        "H_quadratic": None,
    }
    if args.cdf_atol is not None:
        twice_r = 2 * mp.exp(s)
        bands = np.array([float(twice_r * v / (1 + twice_r * v)) for v in eig])
        factor, err = contour_factor(bands, float(mp.exp(s) * delta2), args.cdf_atol)
        log_H = rate + mp.log(factor)
        result.update(
            log_H_contour=float(log_H),
            H_quadratic=float((log_H + leading_terms) / L**2),
            contour_factor_abs_error_est=err,
        )
    return result


def gram_factor(t, delta):
    # After pivot p the conditional covariance is the original kernel
    # multiplied on both sides by the signed product of tanh((t-p)/2).
    prod = np.ones_like(t)
    prior_sd = np.exp(-t / 2) / math.sqrt(2)
    cols = []
    while (sd := (abs(prod) * prior_sd)).max() > np.finfo(float).eps * delta:
        i = sd.argmax()
        cols.append(prod * prior_sd / np.cosh((t - t[i]) / 2))
        prod *= np.tanh((t - t[i]) / 2)
    return np.column_stack(cols)


def paths(args, L):
    delta = math.exp(-L)
    x, w = roots_legendre(args.nodes)
    q, w = (x + 1) * args.end / 2, w * args.end / 2
    grid = np.linspace(0, args.end, args.grid)
    profile = L * np.linspace(0, 2, 5)
    if profile[-1] > args.end:
        raise ValueError("end must cover [0,2L]")
    t = np.concatenate([q, profile, grid])
    base = gram_factor(t, delta)
    _, sv, vt = np.linalg.svd(np.sqrt(w[:, None]) * base[: len(q)], full_matrices=True)
    eig = np.zeros(len(vt))
    eig[: len(sv)] = sv**2

    def residual(s):
        return np.sum(eig / (1 + 2 * math.exp(s) * eig)) / delta**2 - 1

    if eig.sum() <= delta**2:
        raise ValueError("radius exceeds the untilted RMS")
    lo, hi = -1.0, 1.0
    while residual(lo) < 0:
        lo *= 2
    while residual(hi) > 0:
        hi *= 2
    s = brentq(residual, lo, hi)
    r = math.exp(s)
    damp = 1 + 2 * r * eig
    # Sensitivity of the small singular values needed by the tilt.
    if np.finfo(float).eps * sv[0] * math.sqrt(2 * r) >= 1:
        raise ArithmeticError("saddle modes are unresolved in double precision")
    modes = ((base[len(q) :] @ vt.T) / np.sqrt(damp)) / delta
    var_ratio = (modes[: len(profile)] ** 2).sum(axis=1)
    rng = np.random.default_rng(args.seed)
    hits = np.zeros(len(args.C), dtype=int)
    weight_sum = 0.0
    weight_sq = 0.0
    remaining = args.samples
    while remaining:
        count = min(args.batch, remaining)
        z = rng.standard_normal((len(eig), count))
        maxima = np.abs(modes[len(profile) :] @ z).max(axis=0)
        hits += (maxima <= np.array(args.C)[:, None]).sum(axis=1)
        excess = r * ((eig / damp) @ (z * z) - delta**2)
        weights = np.exp(excess[excess <= 0])
        weight_sum += weights.sum()
        weight_sq += weights @ weights
        remaining -= count
    saddle = r * delta**2 - np.log(damp).sum() / 2
    avg = weight_sum / args.samples
    return {
        "log_r": s,
        "saddle_log_bound": saddle,
        "log_H": saddle + math.log(avg) if avg else None,
        "log_H_mc_se": math.sqrt(
            max(0.0, weight_sq / args.samples - avg**2) / args.samples
        )
        / avg
        if avg
        else None,
        "variance_over_delta2": var_ratio.tolist(),
        "observations": args.samples,
        "C": args.C,
        "sup_grid_hits": hits.tolist(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    spec = sub.add_parser("spectrum")
    spec.add_argument("--digits", type=int, required=True)
    spec.add_argument(
        "--cdf-atol",
        type=float,
        help="absolute tolerance on the saddle correction factor",
    )
    sim = sub.add_parser("paths")
    for opt in ["grid", "samples", "batch", "seed"]:
        sim.add_argument("--" + opt, type=int, required=True)
    sim.add_argument("--C", nargs="+", type=float, required=True)
    for cmd in [sim, spec]:
        cmd.add_argument("--L", nargs="+", required=True)
        cmd.add_argument("--nodes", type=int, required=True)
        cmd.add_argument("--end", required=True)
    args = parser.parse_args()
    if args.mode == "paths" and min(args.grid - 1, args.samples, args.batch) <= 0:
        parser.error("need a grid with endpoints, positive batch and sample sizes")
    if args.mode == "spectrum" and (
        args.digits <= 0 or (args.cdf_atol is not None and not 0 < args.cdf_atol < 1)
    ):
        parser.error("positive digit count and CDF tolerance in (0,1) required")
    if args.mode == "spectrum":
        mp.mp.dps = args.digits
    parse_scale = mp.mpf if args.mode == "spectrum" else float
    try:
        args.end = parse_scale(args.end)
        args.L = [parse_scale(level) for level in args.L]
    except ValueError as exc:
        parser.error(str(exc))
    if args.nodes <= 0 or not all(mp.isfinite(v) and v > 0 for v in [args.end, *args.L]):
        parser.error("finite positive scales and a positive quadrature size required")
    eig = spectrum(args) if args.mode == "spectrum" else None
    for level in args.L:
        result = (
            spectral_saddle(args, eig, mp.mpf(level))
            if eig is not None
            else paths(args, level)
        )
        print(json.dumps(dict(L=float(level), **result)), flush=True)
