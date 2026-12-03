/-
Follow-up T3: strengthened trace API for `basisTrace` (see `TraceDimension.lean`).

`basisTrace b W = ∑' i, (⟪b i, W (b i)⟫_ℂ).re` is the real part of the diagonal
sum of `W` in a Hilbert basis `b`.  Here we record the basic algebraic
properties of this trace: nonnegativity for positive quadratic forms,
normalisation at the identity, additivity, real homogeneity and vanishing at
zero.  The additivity/homogeneity/identity statements are proved in finite
dimension (`[Fintype ι]`), where the basis diagonal sum is an honest finite sum;
nonnegativity and vanishing at zero hold for arbitrary index types `ι`.
-/
import TraceDimension
import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped InnerProductSpace

namespace NullConeGravity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **1. Nonnegativity.**  If every diagonal value of `W`'s quadratic form is
nonnegative, then the basis trace is nonnegative.  No summability or finite
dimension hypothesis is needed: Lean's real `tsum` of a nonnegative family is
nonnegative (it is `0` if the family is not summable). -/
theorem basisTrace_nonneg {ι : Type*} (b : HilbertBasis ι ℂ E) (W : E →L[ℂ] E)
    (hW : ∀ x : E, 0 ≤ (⟪x, W x⟫_ℂ).re) :
    0 ≤ basisTrace b W := by
  rw [basisTrace]
  exact tsum_nonneg fun i => hW (b i)

omit [CompleteSpace E] in
/-- **2. Trace of the identity.**  Every diagonal entry of the identity is `1`,
so in finite dimension the basis trace equals the cardinality of the basis. -/
theorem basisTrace_one {ι : Type*} [Fintype ι] (b : HilbertBasis ι ℂ E) :
    basisTrace b (1 : E →L[ℂ] E) = (Fintype.card ι : ℝ) := by
  rw [basisTrace, tsum_fintype]
  have h : ∀ i, (⟪b i, (1 : E →L[ℂ] E) (b i)⟫_ℂ).re = 1 := by
    intro i
    simp [b.orthonormal.norm_eq_one i]
  calc
    ∑ i : ι, (⟪b i, (1 : E →L[ℂ] E) (b i)⟫_ℂ).re = ∑ _i : ι, (1 : ℝ) :=
      Finset.sum_congr rfl fun i _ => h i
    _ = (Fintype.card ι : ℝ) := by simp

omit [CompleteSpace E] in
/-- **3. Additivity.**  In finite dimension the basis trace is additive.  The
hypothesis `[Fintype ι]` is essential: without summability of both diagonals the
infinite `tsum` versions are not additive in general. -/
theorem basisTrace_add {ι : Type*} [Fintype ι] (b : HilbertBasis ι ℂ E)
    (W W' : E →L[ℂ] E) :
    basisTrace b (W + W') = basisTrace b W + basisTrace b W' := by
  rw [basisTrace, basisTrace, basisTrace, tsum_fintype, tsum_fintype, tsum_fintype,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [inner_add_right]

omit [CompleteSpace E] in
/-- **4. Real homogeneity.**  In finite dimension the basis trace is `ℝ`-linear
in its operator argument.  (It is not `ℂ`-linear: the trace of the diagonal
entries is only the real part of a complex quantity.) -/
theorem basisTrace_smul {ι : Type*} [Fintype ι] (b : HilbertBasis ι ℂ E)
    (r : ℝ) (W : E →L[ℂ] E) :
    basisTrace b (r • W) = r * basisTrace b W := by
  rw [basisTrace, basisTrace, tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (r • W) (b i) = (r : ℂ) • W (b i) from rfl, inner_smul_right]
  simp

omit [CompleteSpace E] in
/-- **5. Vanishing at zero.**  The basis trace of the zero operator is zero, for
an arbitrary index type (no finite dimension needed). -/
theorem basisTrace_zero {ι : Type*} (b : HilbertBasis ι ℂ E) :
    basisTrace b (0 : E →L[ℂ] E) = 0 := by
  rw [basisTrace]
  simp

end NullConeGravity

#print axioms NullConeGravity.basisTrace_nonneg
#print axioms NullConeGravity.basisTrace_one
#print axioms NullConeGravity.basisTrace_add
#print axioms NullConeGravity.basisTrace_smul
#print axioms NullConeGravity.basisTrace_zero
