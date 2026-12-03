import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Trace, uniform lower bounds, and finite dimension

This file formalizes the operator-algebraic core of the finite-dimensionality
argument used in §5.2 of Chandrasekaran's null-cone quantization, and isolates
the step emphasized by Mogni's comment: once the closed preparation is bounded
below by a positive multiple of the identity, a finite trace forces the Hilbert
space to be finite dimensional.  Because finite dimension also gives a finite
trace, the finiteness of the trace is *equivalent* to the conclusion; it cannot
therefore serve as an independent hypothesis in a proof of finite
dimensionality.

The trace is taken along a Hilbert basis of a complex Hilbert space.  For a
positive operator the value is independent of the basis, but only the
basis-relative version is needed below; basis independence is not formalized.
-/

set_option linter.style.haveILetI false

namespace NullConeGravity

open scoped InnerProductSpace

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The real part of the basis diagonal sum.  For a positive operator this is
the usual trace when the diagonal is summable.  Lean's real `tsum` is `0` on a
non-summable family, so this is not an extended-valued trace; basis independence
and a general trace-class API are not formalized here. -/
noncomputable def basisTrace {ι : Type v} (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) : ℝ :=
  ∑' i, (⟪b i, W (b i)⟫_ℂ).re

omit [CompleteSpace E] in
/-- A uniform lower bound on the quadratic form gives a lower bound on every
basis diagonal entry. -/
theorem le_re_inner_apply_of_uniform_lower {ι : Type v} (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) {c : ℝ}
    (hW : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re) (i : ι) :
    c ≤ (⟪b i, W (b i)⟫_ℂ).re := by
  have h := hW (b i)
  simpa only [b.orthonormal.norm_eq_one i, one_pow, mul_one] using h

omit [CompleteSpace E] in
/-- A uniform lower bound bounds the cardinality of a finite basis from above
by the trace divided by the lower bound. -/
theorem card_le_basisTrace_div {ι : Type v} [Fintype ι] (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hW : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re) :
    (Fintype.card ι : ℝ) ≤ basisTrace b W / c := by
  have hterm : ∀ i, c ≤ (⟪b i, W (b i)⟫_ℂ).re :=
    le_re_inner_apply_of_uniform_lower b W hW
  have hsum : (Fintype.card ι : ℝ) * c ≤ basisTrace b W := by
    rw [basisTrace, tsum_fintype]
    calc
      (Fintype.card ι : ℝ) * c = ∑ _i : ι, c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ i : ι, (⟪b i, W (b i)⟫_ℂ).re :=
        Finset.sum_le_sum fun i _ => hterm i
  rwa [le_div_iff₀ hc]

omit [CompleteSpace E] in
/-- An upper bound on the quadratic form bounds the trace by the dimension. -/
theorem basisTrace_le_card {ι : Type v} [Fintype ι] (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E)
    (hW : ∀ x : E, (⟪x, W x⟫_ℂ).re ≤ ‖x‖ ^ 2) :
    basisTrace b W ≤ (Fintype.card ι : ℝ) := by
  rw [basisTrace, tsum_fintype]
  calc
    ∑ i : ι, (⟪b i, W (b i)⟫_ℂ).re ≤ ∑ _i : ι, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h := hW (b i)
      simpa only [b.orthonormal.norm_eq_one i, one_pow] using h
    _ = (Fintype.card ι : ℝ) := by simp

omit [CompleteSpace E] in
/-- **Finite trace forces finite dimension** under a uniform positive lower
bound.  This is the Hilbert-basis form of Proposition 5.1 of Mogni's comment:
the equivalence in `finite_iff_basisTrace_summable` shows that a finite trace
already implies the conclusion, so it is not an independent input. -/
theorem finite_of_basisTrace_summable {ι : Type v} (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hW : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re)
    (hsum : Summable fun i => (⟪b i, W (b i)⟫_ℂ).re) :
    Finite ι := by
  by_contra hinf
  have huniv : (Set.univ : Set ι).Infinite :=
    Set.infinite_univ_iff.mpr (not_finite_iff_infinite.mp hinf)
  obtain ⟨n, hn⟩ := exists_nat_gt (basisTrace b W / c)
  obtain ⟨s, -, hs_card⟩ := huniv.exists_subset_card_eq n
  have hterm : ∀ i, 0 ≤ (⟪b i, W (b i)⟫_ℂ).re := by
    intro i
    exact (hc.le.trans (le_re_inner_apply_of_uniform_lower b W hW i))
  have hlower : (s.card : ℝ) * c ≤ basisTrace b W := by
    calc
      (s.card : ℝ) * c = ∑ _i ∈ s, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ s, (⟪b i, W (b i)⟫_ℂ).re :=
        Finset.sum_le_sum fun i _ => le_re_inner_apply_of_uniform_lower b W hW i
      _ ≤ basisTrace b W := hsum.sum_le_tsum s fun i _ => hterm i
  rw [hs_card] at hlower
  have hnle : (n : ℝ) ≤ basisTrace b W / c := by
    rwa [le_div_iff₀ hc]
  linarith

omit [CompleteSpace E] in
/-- In finite dimension, the trace is finite and the uniform lower bound gives
`c * dim ≤ Tr W`; with the upper bound one also gets `Tr W ≤ dim`. -/
theorem basisTrace_bounds {ι : Type v} [Fintype ι] (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re)
    (hupper : ∀ x : E, (⟪x, W x⟫_ℂ).re ≤ ‖x‖ ^ 2) :
    (Fintype.card ι : ℝ) * c ≤ basisTrace b W ∧
      basisTrace b W ≤ (Fintype.card ι : ℝ) := by
  constructor
  · exact (le_div_iff₀ hc).mp (card_le_basisTrace_div b W hc hlower)
  · exact basisTrace_le_card b W hupper

omit [CompleteSpace E] in
/-- The converse: in finite dimension the basis trace is automatically
summable.  Combining with `finite_of_basisTrace_summable`, the closed trace is
finite exactly when the accepted space is finite dimensional. -/
theorem summable_basisTrace_of_finite {ι : Type v} [Finite ι]
    (b : HilbertBasis ι ℂ E) (W : E →L[ℂ] E) :
    Summable fun i => (⟪b i, W (b i)⟫_ℂ).re := by
  letI : Fintype ι := Fintype.ofFinite ι
  exact (hasSum_fintype _).summable

omit [CompleteSpace E] in
/-- **Proposition 5.1 of Mogni's comment, equivalence form**: under the uniform
lower bound `c • 1 ≤ W`, the closed trace is finite iff the accepted Hilbert
space is finite dimensional.  Hence finiteness of the trace is equivalent to
finite dimensionality and cannot be used as an independent hypothesis. -/
theorem finite_iff_basisTrace_summable {ι : Type v} (b : HilbertBasis ι ℂ E)
    (W : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re) :
    Finite ι ↔ Summable fun i => (⟪b i, W (b i)⟫_ℂ).re :=
  ⟨fun _ => summable_basisTrace_of_finite b W,
    fun hsum => finite_of_basisTrace_summable b W hc hlower hsum⟩

omit [CompleteSpace E] in
/-- Contrapositive form of the no-go: in infinite dimension no operator bounded
below by `c • 1` with `c > 0` can have a finite basis trace. -/
theorem not_summable_basisTrace_of_infinite [Infinite ι]
    (b : HilbertBasis ι ℂ E) (W : E →L[ℂ] E) {c : ℝ} (hc : 0 < c)
    (hlower : ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re) :
    ¬ Summable fun i => (⟪b i, W (b i)⟫_ℂ).re := by
  intro hsum
  exact (not_finite_iff_infinite.mpr inferInstance)
    (finite_of_basisTrace_summable b W hc hlower hsum)

end NullConeGravity

#print axioms NullConeGravity.card_le_basisTrace_div
#print axioms NullConeGravity.basisTrace_le_card
#print axioms NullConeGravity.finite_of_basisTrace_summable
#print axioms NullConeGravity.basisTrace_bounds
#print axioms NullConeGravity.summable_basisTrace_of_finite
#print axioms NullConeGravity.finite_iff_basisTrace_summable
#print axioms NullConeGravity.not_summable_basisTrace_of_infinite
