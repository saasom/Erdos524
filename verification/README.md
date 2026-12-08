# Verification record

The standalone release package was built and audited on 8 December 2026.
The endpoint audit and source-hash checks passed by 06:00:49 UTC.

## Standalone build

`lake build` completed successfully: **8,429 jobs** (wall time 1m43s). This build
started with no project `.lake/build` directory; it rebuilt all packaged local
sources from scratch while reusing the cached pinned external dependencies.

- Lean: `leanprover/lean4:v4.30.0-rc2`.
- Mathlib commit: `5450b53e5ddc75d46418fabb605edbf36bd0beb6`.
- Local source package: **117 Lean files, 26,664 lines** (`Audit.lean`,
  `Erdos.lean`, `Erdos/Problem524.lean`, and the 114-module minimal closure of
  `Erdos.Problem524.Final`: 51 in `Problem524`, 28 in `Problem1144`, 34 in
  `Problem520`, 1 in `Shared`). Zero prime number theorem, sieve, or third-party
  Lean ports are included.
- All 117 entries in [source-snapshot.sha256](source-snapshot.sha256) passed
  SHA-256 verification against the source package that was built.

## Actual endpoint audit

[axiom-audit.txt](axiom-audit.txt) is the unedited output of
`lake env lean Audit.lean` in the standalone package. Lean exited successfully,
and `scripts/check_axioms.py` accepted the report. All nine public endpoints
(`cauchyDetUpper`, `finiteGaussSmallBallThetaOne`, `erdos524_upperEnvelope`,
`erdos524_theta1_bounds`, `erdos524_theta1_liminf`, `erdos524_theta1`,
`erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, and `erdos524`)
depend on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The report also checks the full elaborated types of `Erdos.Problem524.erdos524_theta1`
and `Erdos.Problem524.erdos524`, with zero unproved hypotheses.

The local audit includes a Lake warning about local changes in the shared local
Mathlib checkout; no tracked Lean source was modified. The release pins the
upstream commit in `lake-manifest.json`, and GitHub Actions fetches a fresh
upstream checkout.

## Reproduce

From the repository root, with Git, Elan, and Python 3 installed:

```sh
sha256sum --check verification/source-snapshot.sha256
lake exe cache get
lake build
lake env lean Audit.lean | tee axiom-audit.txt
python3 scripts/check_axioms.py axiom-audit.txt
```

On macOS, use `shasum -a 256 -c verification/source-snapshot.sha256` for the
first command. The [GitHub Actions workflow](../.github/workflows/verify.yml)
repeats the source-hash check, build, and endpoint audit, and uploads the new
audit report as a build artifact.

The final theorem source (`Erdos/Problem524/Final.lean`) has SHA-256
`2e8f6c422d2474f8d476739fb035793913131c9565ab4b35b12dfb6b09a2909b`.
