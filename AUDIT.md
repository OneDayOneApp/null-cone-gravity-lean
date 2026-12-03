# Multi-agent audit (2026-12-03)

Five independent read-only auditors reviewed commit `f04c5a1` and the working tree of
this repository. This note records their verdicts and the changes made in response.

## Auditors

| Agent | Scope | Verdict |
| --- | --- | --- |
| build-axioms | `lake build`, `sorry`/axiom hygiene, module registry, remote HEAD | pass_with_issues |
| paper-fidelity | Lean statements vs. arXiv:2611.34924v2, Mogni arXiv:2611.40520 | pass_with_issues |
| logic-adversary | vacuity, circularity, hidden assumptions, statement weakening | pass_with_issues |
| docs-repo | README/CHECKLIST/ROADMAP consistency, links, GitHub state | pass_with_issues |
| proof-review | line-by-line review of `TraceDimension.lean` | completed (see below) |

## Verified

- Current HEAD: `Build completed successfully (2717 jobs)`, exit code 0.
- 20 Lean modules registered in `lakefile.toml`; all are in `defaultTargets`.
- (The first-round numbers `16 modules / 2709 jobs / 43 axiom prints` describe the
  historical commit `f04c5a1`/`ebfdf94`, not the current tree.)
- No `sorry`, `admit`, custom `axiom`, `unsafe`, `opaque`, or `@[extern]`.
- All 56 `#print axioms` audited theorems at the current tree depend only on
  `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`.
- All distinct theorem/definition names cited in README/CHECKLIST/ROADMAP exist (the count grows as modules are added; the current tree is the source of truth).
- Working tree clean; local `main` HEAD equals `origin/main` at the time of the audit.

## Issues found and corrected

1. **Untracked `.gitignore`.** The file existed locally but was hidden by the
   operator's global gitignore. A fresh clone therefore had no ignore rules.
   It is now tracked.
2. **README contradiction.** The sentence "a finite closed norm cannot by itself
   establish finite dimensionality" contradicted the preceding statement that a
   finite trace does force finite dimension. The text now states the precise
   point: the trace's finiteness is *equivalent* to finite dimensionality under
   the uniform lower bound, so it cannot serve as an independent premise.
3. **README omitted two registered modules.** `AreaPartition.lean` and
   `AreaBandBasis.lean` are now documented.
4. **Area-spectral overclaim.** `AreaSpectralMeasure` was described as "the
   spectral measure of the area operator", but the structure only assumes an
   abstract finitely additive PVM commuting with `area`; the resolution identity
   `area = ∫ λ dP(λ)` is not assumed. The module docstring, README, CHECKLIST and
   ROADMAP now state this explicitly. The corresponding checklist item was split:
   the conditional band-projection theorem remains checked; constructing the
   physical spectral measure and proving `proj s = 1_s(area)` is now an explicit
   open item.
5. **`finite_area_spectrum_on_band` scope.** It is now documented as a generic
   charpoly counting bound applied to the restriction, not as a proof that the
   band subspace is a spectral subspace of `area`.
6. **Clock sector wording.** ROADMAP now says the allowed sector is nonzero
   *given an allowed eigenvalue*, matching the Lean hypothesis.
7. **TraceDimension limitations.** README now records that `basisTrace` is
   basis-relative, that no general trace-class API is used, and that the theorem
   concludes `Finite ι` (finite Hilbert-basis index) rather than
   `FiniteDimensional`.
8. **Cosmetic duplicates.** Removed the duplicate `omit [CompleteSpace E] in`
   in `ClockProjection.lean` and the duplicate `proj_isSelfAdjoint'` wrapper in
   `AreaSpectralProjection.lean`.
9. **Zenodo citation.** Updated to the version record `24572346`.
10. **Fresh-clone build.** README now mentions `lake exe cache get` before
    `lake build`.

## Second-round post-fix audit (commit 296c10c)

A focused three-agent re-audit confirmed the build and the ten fixes, and found
three residual documentation issues, now corrected:

1. The `area` field docstring still called the abstract PVM "the spectral measure
   of the area operator". It now says only that `area` commutes with the PVM, and
   that no spectral resolution is assumed.
2. The file heading and the `area_commute` docstring still used "spectral measure"
   / "operator they decompose" language. Both now refer to abstract spectral data.
3. `TraceDimension.lean` docstrings still framed finite trace as an independent
   input; they now state that finite trace is *equivalent* to finite dimension and
   therefore not independent. The same clarification was applied to README.

The proof reviewer independently rechecked every theorem in `TraceDimension.lean`
and found no proof error. It confirmed: the lower bound is applied correctly at
basis vectors; `Set.Infinite.exists_subset_card_eq` works for arbitrary (including
uncountable) Hilbert bases; `Summable.sum_le_tsum` is used with the right
nonnegativity hypothesis; the equivalence and no-go corollary are sound. Residual
limitations are definitional, not logical: `basisTrace` is `Re Tr` along a fixed
basis, Lean's real `tsum` is `0` on non-summable families. No trace-class,
cyclicity, basis-independence, or `C_b` connection is formalized; positivity and
finite-dimensional real linearity are supplied separately by `TraceAPI.lean`.

## Follow-up formalization round (commit 2ac487c)

Four additional agents each produced and compiled an isolated module; all four are
now integrated:

- `FiniteIndexBridge.lean`: `Finite ι ↔ FiniteDimensional ℂ E` for a Hilbert basis.
- `TraceAPI.lean`: nonnegativity, identity, additivity, real
  homogeneity, and zero law for `basisTrace`.
- `CommutatorUncertainty.lean`: `‖⟪ψ, [A,B]ψ⟫‖ ≤ ‖Aψ‖² + ‖Bψ‖²` for self-adjoint
  `A`, `B`.
- `AreaBandComposition.lean`: composes `exists_finite_area_partition` with
  `exists_area_band_cardinal_eq`.

All four compile with only the three standard axioms. These close the
`Finite ι`/`FiniteDimensional` bridge and add the operator-uncertainty and trace
API pieces, but they do **not** formalize Mogni's full linearised clock no-go,
basis independence of the trace, trace-class theory, or the paper's `C_b`.

## Remaining known gaps

- Constructing the area operator's spectral measure (resolution identity).
- Basis-independence of `basisTrace` and a general trace-class/Hilbert–Schmidt API.
- The paper's actual \(C_b\) operator, the closed preparation, and its finite trace.
- Independent convergence of glued cut sums to the uncut amplitude.
- Continuum limit, clock self-adjointness/dense domain, and the identification of
  the band sector with the causal-diamond sector.
- One-loop determinant, Bekenstein–Hawking entropy/log correction, and semiclassical
  Einstein equations remain conditional targets, not theorems.

## Interpretation

The audit found **no proof failure and no `sorry`/custom axiom**. The substantive
issues were specification and documentation: the Lean development proves a
conditional algebraic skeleton, and several docstrings previously suggested more
than the structures assume. Those overclaims have been removed or narrowed. The
remaining gaps are the analytic and physical inputs that the Lean development does
not claim to supply.
