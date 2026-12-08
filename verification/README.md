# Verification record

The standalone release package was built and audited on 8 December 2026
(including the Kolmogorov 0–1 exact deterministic constant upgrade in
`ExactConstant.lean`).

## Standalone build

`lake build` completed successfully: **8,430 jobs**. The initial clean-project
build started with no `.lake/build` directory and rebuilt all packaged local
sources from scratch while reusing the cached pinned external dependencies.

- Lean: `leanprover/lean4:v4.30.0-rc2`.
- Mathlib commit: `5450b53e5ddc75d46418fabb605edbf36bd0beb6`.
- Local source package: **118 Lean files, 27,076 lines** (`Audit.lean`,
  `Erdos.lean`, `Erdos/Problem524.lean`, and the 115-module minimal closure of
  `Erdos.Problem524.Final`: 52 in `Problem524`, 28 in `Problem1144`, 34 in
  `Problem520`, 1 in `Shared`). Zero prime number theorem, sieve, or third-party
  Lean ports are included.
- All 118 entries in [source-snapshot.sha256](source-snapshot.sha256) passed
  SHA-256 verification against the source package that was built.

## Actual endpoint audit

[axiom-audit.txt](axiom-audit.txt) is the unedited output of
`lake env lean Audit.lean` in the standalone package. Lean exited successfully,
and `scripts/check_axioms.py` accepted the report. All eleven public endpoints
(`cauchyDetUpper`, `finiteGaussSmallBallThetaOne`, `erdos524_upperEnvelope`,
`erdos524_theta1_bounds`, `erdos524_theta1_liminf`, `erdos524_theta1`,
`erdos524_theta1_exact_liminf`, `erdos524_exactConstant`,
`erdos524_lowerEnvelope_bounds`, `erdos524_lowerEnvelope`, and `erdos524`)
depend on exactly:

```text
[propext, Classical.choice, Quot.sound]
```

The report also checks the full elaborated types of
`Erdos.Problem524.erdos524_exactConstant`, `Erdos.Problem524.erdos524_theta1`,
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

Key source hashes:
- `Erdos/Problem524/Final.lean`: `9330ad2db64377485793f117403f352f96bc670a6cd4d19cf40163ce30be701c`
- `Erdos/Problem524/ExactConstant.lean`: `38edc0f9288b35296de5d11f1bf765f998f5dceba3a3177283baef1773ebbfe4`
