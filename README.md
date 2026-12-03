# Null-Cone Gravity in Lean 4

Lean 4 + Mathlib formalization of the **conditional algebraic skeleton** of

> Venkatesa Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
> arXiv:[2611.34924v2](https://arxiv.org/abs/2611.34924v2).

This repository does **not** claim to prove the paper's nonperturbative physics. It isolates
the algebraic and order-theoretic steps that can be checked independently of the Lorentzian
path integral, makes their hypotheses explicit, and records where the paper's central
finite-dimensionality argument still needs independent analytic input.

## Status

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| Mathlib | `v4.33.1` |
| Registered modules | 16 |
| `lake build` | `2709 jobs`, exit code 0 |
| `sorry` / `admit` | 0 |
| Custom axioms | 0 |
| Axiom footprint of audited theorems | `propext`, `Classical.choice`, `Quot.sound` |

## What is formalized

- **Area-band spectral projections** (`AreaSpectralProjection.lean`)
  A projection-valued spectral measure with the area operator, self-adjoint band
  projections, idempotence, orthogonality of disjoint bands, finite-partition
  completeness, and invariance/restriction of the area operator to a band sector.

- **Finite-dimensional clock readings** (`ClockProjection.lean`)
  For a finite-dimensional self-adjoint clock, the orthonormal eigenbasis, the
  allowed-reading sector, its orthogonal spectral projection, nonvanishing of the
  sector when an allowed eigenvalue exists, and invariance of the sector.

- **Trace versus dimension** (`TraceDimension.lean`)
  Along a Hilbert basis, a positive uniform lower bound plus a finite trace forces
  finite dimension; conversely finite dimension gives a finite trace. This is the
  Hilbert-basis form of Proposition 5.1 in Mogni's comment and shows that a finite
  closed norm cannot by itself establish finite dimensionality.

- **Conditional finite-dimensionality and gluing** (`CausalDiamond.lean`,
  `CausalDiamondBoost.lean`, `GluingContinuity.lean`, `BoostEstimate.lean`)
  Finite-dimensionality conclusions from explicit cut-weight, boost, sign, and gluing
  hypotheses; summed-matrix-coefficient convergence; scalar boost budgets.

- **Finite cycles, weights, and cut projections** (`AreaCycles.lean`,
  `CycleWeights.lean`, `CutProjections.lean`, `NullConeGravity.lean`)
  Area-band cardinality pigeonhole, cycle coordinates, band-weight bounds, strong
  convergence of finite-basis projections, and the conditional gluing contradiction.

- **Classical focusing** (`NullConeGravity.lean`, `Focusing.lean`, `BoostOperator.lean`)
  The area-radius equation from the scalar Raychaudhuri constraint, the shear-free
  focusing comparison, and the phase-expectation estimate underlying the boost bound.

- **Finite area spectrum** (`AreaSpectrum.lean`)
  For a finite-dimensional sector, the area spectrum and each eigenspace have
  dimension at most the sector dimension.

## What is not formalized

- The construction of the spectral measure from a self-adjoint area operator.
- The Lorentzian path integral, its measure, and the continuum limit.
- Self-adjointness and dense domain of the gravitational clock with all modes.
- Independent convergence of glued cut sums to the uncut amplitude.
- The identification of the area-band sector with the paper's causal-diamond sector.
- The one-loop determinant, Bekenstein-Hawking entropy, logarithmic correction, and
  semiclassical Einstein equations as theorems (they appear only as conditional
  targets in the roadmap).

In particular, `TraceDimension.lean` formalizes the equivalence

\[
\operatorname{Tr}(W)<\infty
\quad\Longleftrightarrow\quad
\dim\mathcal H<\infty
\]

under a uniform positive lower bound \(c\,\mathbf 1\le W\). Hence the finite closed
trace used in the paper's §5.2 cannot serve as an independent proof of finite
dimensionality; an independent convergence/finiteness input is still required.
See

- C. J. Mogni, *Comment on "An algebraic quantization of gravity from the null cone"*,
  arXiv:[2611.40520](https://arxiv.org/abs/2611.40520).
- R. Sherwood, *On closed gluing and finite-dimensionality in null-cone quantum gravity*,
  Zenodo:[24572345](https://zenodo.org/records/24572345).

## Reproduce

```bash
# Lean toolchain and Mathlib are pinned in lean-toolchain / lakefile.toml
lake build
```

The build output ends with `Build completed successfully (2709 jobs).`

Individual audits:

```bash
grep -rn "#print axioms" *.lean
grep -rn "sorry" *.lean || echo "no sorry"
```

## Documentation

- [CHECKLIST.md](CHECKLIST.md): item-by-item proof checklist and theorem names.
- [ROADMAP.md](ROADMAP.md): dependency structure, completed stages, and open gaps.

## References

- V. Chandrasekaran, arXiv:[2611.34924v2](https://arxiv.org/abs/2611.34924v2).
- C. J. Mogni, arXiv:[2611.40520](https://arxiv.org/abs/2611.40520).
- R. Sherwood, Zenodo:[24572345](https://zenodo.org/records/24572345).
