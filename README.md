# Null-Cone Gravity in Lean 4

[English](README.md) · [简体中文](README.zh-CN.md)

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
| Registered modules | 20 |
| `lake build` | `2717 jobs`, exit code 0 |
| `sorry` / `admit` | 0 |
| Custom axioms | 0 |
| Axiom footprint of audited theorems | `propext`, `Classical.choice`, `Quot.sound` |

## What is formalized

- **Area-band spectral projections** (`AreaSpectralProjection.lean`)
  An abstract finitely additive projection-valued measure commuting with a
  self-adjoint area operator; band projections that are self-adjoint by structure
  hypothesis, idempotence (`proj_idem`), orthogonality of disjoint bands,
  finite-partition completeness, and invariance of the area operator on each band
  subspace. The resolution identity
  `area = ∫ λ dP(λ)` is **not** assumed, so these are conditional spectral
  statements, not a construction of the area operator's spectral measure.

- **Finite-dimensional clock readings** (`ClockProjection.lean`)
  A finite-dimensional model (not the unbounded clock of §5.2): for a symmetric
  clock on a finite-dimensional complex Hilbert space, the orthonormal eigenbasis,
  the allowed-reading sector, its orthogonal spectral projection, nonvanishing of
  the sector when an allowed eigenvalue exists, and invariance of the sector.

- **Index finiteness vs. finite dimensionality** (`FiniteIndexBridge.lean`)
  For a Hilbert basis `b : HilbertBasis ι ℂ E`, `Finite ι ↔ FiniteDimensional ℂ E`.
  This lets the `Finite ι` conclusions of `TraceDimension.lean` be read as finite
  dimensionality of the accepted Hilbert space.

- **Trace API** (`TraceAPI.lean`)
  Nonnegativity for positive quadratic forms, normalisation at the identity,
  additivity, real homogeneity, and vanishing at zero for `basisTrace`. The
  algebraic laws are finite-dimensional; nonnegativity and the zero law hold for
  arbitrary index types.

- **Commutator uncertainty** (`CommutatorUncertainty.lean`)
  For self-adjoint `A`, `B`: `‖⟪ψ, [A,B] ψ⟫‖ ≤ ‖Aψ‖² + ‖Bψ‖²`, together with the
  sharper `2‖Aψ‖‖Bψ‖` bound. This is the operator-algebraic core of the linearised
  clock no-go, not the full no-go itself.

- **Trace versus dimension** (`TraceDimension.lean`)
  Along a Hilbert basis, a positive uniform lower bound plus a finite trace forces
  finite dimension; conversely finite dimension gives a finite trace. This is the
  Hilbert-basis form of Proposition 5.1 in Mogni's comment. Because finiteness of
  the basis trace is *equivalent* to finite dimensionality under the lower bound,
  it cannot serve as an independent hypothesis from which finite dimension is
  derived; the paper's gluing argument needs a separate convergence argument for
  the closed amplitude, not just this equivalence.

- **Conditional finite-dimensionality and gluing** (`CausalDiamond.lean`,
  `CausalDiamondBoost.lean`, `GluingContinuity.lean`, `BoostEstimate.lean`)
  Finite-dimensionality conclusions from explicit cut-weight, boost, sign, and gluing
  hypotheses; summed-matrix-coefficient convergence; scalar boost budgets.

- **Finite area partitions and band bases** (`AreaPartition.lean`,
  `AreaBandBasis.lean`, `AreaBandComposition.lean`)
  Finite partitions of a bounded area range with deviation bounds, the synthesis
  of band-labelled Hilbert bases from orthogonal band subspaces with dense total
  span, and the composition of the partition theorem with the cardinality
  pigeonhole for a band carrying the full index cardinality.

- **Finite cycles, weights, and cut projections** (`AreaCycles.lean`,
  `CycleWeights.lean`, `CutProjections.lean`, `NullConeGravity.lean`)
  Area-band cardinality pigeonhole, cycle coordinates, band-weight bounds, strong
  convergence of finite-basis projections, and the conditional gluing contradiction.

- **Classical focusing** (`NullConeGravity.lean`, `Focusing.lean`, `BoostOperator.lean`)
  The area-radius equation from the scalar Raychaudhuri constraint, the shear-free
  focusing comparison, and the phase-expectation estimate underlying the boost bound.

- **Finite area spectrum** (`AreaSpectrum.lean`)
  For a finite-dimensional sector, the spectrum and each eigenspace have dimension
  at most the sector dimension. This is a generic charpoly counting lemma; applying
  it to the physical area operator still requires the spectral-subspace
  identification that is not formalized here.

## What is not formalized

- The construction of the spectral measure from a self-adjoint area operator, and
  the resolution identity `proj s = 1_s(area)`.
- Basis-independence of `basisTrace`, cyclicity, and a general trace-class API.
  `basisTrace` is the real part of the basis diagonal sum (`Re Tr`), and Lean's real
  `tsum` is `0` on non-summable families, so it is not an extended-valued trace.
  `FiniteIndexBridge.lean` now identifies `Finite ι` with `FiniteDimensional ℂ E`,
  but `TraceDimension.lean` itself still states the basis-index form.
- The Lorentzian path integral, its measure, and the continuum limit.
- Self-adjointness and dense domain of the gravitational clock with all modes.
- Independent convergence of glued cut sums to the uncut amplitude.
- The identification of the area-band sector with the paper's causal-diamond sector.
- The one-loop determinant, Bekenstein-Hawking entropy, logarithmic correction, and
  semiclassical Einstein equations as theorems (they appear only as conditional
  targets in the roadmap).

In particular, `TraceDimension.lean` together with `FiniteIndexBridge.lean`
formalizes the equivalence

\[
\operatorname{Tr}(W)<\infty
\quad\Longleftrightarrow\quad
\dim\mathcal H<\infty
\]

under a uniform positive lower bound \(c\,\mathbf 1\le W\). The forward direction
is the substantive one: a finite basis trace does force finite dimension. The
point for the paper's §5.2 is that this finiteness is *equivalent* to the desired
conclusion, so it cannot be used as an independent hypothesis; one still needs a
separate convergence argument for the closed amplitude.
See

- C. J. Mogni, *Comment on "An algebraic quantization of gravity from the null cone"*,
  arXiv:[2611.40520](https://arxiv.org/abs/2611.40520).
- R. Sherwood, *On closed gluing and finite-dimensionality in null-cone quantum gravity*,
  Zenodo:[24572346](https://zenodo.org/records/24572346).

## Reproduce

```bash
# Lean toolchain and Mathlib are pinned in lean-toolchain / lakefile.toml
# Optional: after Lake fetches Mathlib, use its precompiled cache
lake exe cache get
lake build
```

The build output ends with `Build completed successfully (2717 jobs).`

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
- R. Sherwood, Zenodo:[24572346](https://zenodo.org/records/24572346).
