/-
T2 -- The operator uncertainty inequality behind Mogni's no-go for the positive clock.

For two self-adjoint bounded operators `A B` on a complex Hilbert space `E` and any
state vector `ψ`, the expectation value of the commutator `[A,B] = A*B - B*A` is
controlled by the two "uncertainties" `‖Aψ‖` and `‖Bψ‖`:

    ‖⟪ψ, [A,B] ψ⟫‖  ≤  ‖Aψ‖ ^ 2 + ‖Bψ‖ ^ 2 ,

and in fact by the sharper bound `2 * ‖Aψ‖ * ‖Bψ‖`.

Two remarks on the formalization of the statement.

* `CompleteSpace E` is required: the adjoint `A†` of a continuous linear endomorphism
  (`ContinuousLinearMap.adjoint`) and hence the `Star`/`IsSelfAdjoint` structure on
  `E →L[ℂ] E` are only available for complete inner product spaces (they are built
  from the Fréchet–Riesz representation theorem).

* `Mathlib 4.33.1` has no constant `Complex.abs`: the absolute value of a complex
  number is the norm `‖z‖ : ℝ`.  We therefore state the result with `‖·‖`, which is
  exactly the intended `Complex.abs` of the original statement.  A real-part version
  (`|(…).re|`) is provided as a corollary.
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped InnerProductSpace

namespace NullConeGravity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a self-adjoint operator `A`, `⟨ψ, A (B ψ)⟩ = ⟨A ψ, B ψ⟩`.

This is the only place where self-adjointness enters: it lets us move `A` from the
ket to the bra, so that the commutator expectation becomes a difference of two
inner products of the vectors `Aψ` and `Bψ`. -/
theorem inner_apply_mul_of_isSelfAdjoint
    (A : E →L[ℂ] E) (B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (ψ : E) :
    ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := by
  have hA' : A.adjoint = A := hA
  simpa only [hA'] using A.adjoint_inner_right ψ (B ψ)

/-- The commutator expectation is the difference `⟨Aψ, Bψ⟩ - ⟨Bψ, Aψ⟩`. -/
theorem inner_commutator_eq
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : E) :
    ⟪ψ, (A * B - B * A) ψ⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ - ⟪B ψ, A ψ⟫_ℂ := by
  have hAB : ⟪ψ, A (B ψ)⟫_ℂ = ⟪A ψ, B ψ⟫_ℂ := inner_apply_mul_of_isSelfAdjoint A B hA ψ
  have hBA : ⟪ψ, B (A ψ)⟫_ℂ = ⟪B ψ, A ψ⟫_ℂ := inner_apply_mul_of_isSelfAdjoint B A hB ψ
  rw [sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, inner_sub_right, hAB, hBA]

/-- The sharp uncertainty bound: `‖⟪ψ, [A,B]ψ⟫‖ ≤ 2 * ‖Aψ‖ * ‖Bψ‖`.

Nothing beyond Cauchy–Schwarz and the triangle inequality is used. -/
theorem abs_inner_commutator_le_two_mul
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (ψ : E) :
    ‖⟪ψ, (A * B - B * A) ψ⟫_ℂ‖ ≤ 2 * (‖A ψ‖ * ‖B ψ‖) := by
  rw [inner_commutator_eq A B hA hB ψ]
  calc ‖⟪A ψ, B ψ⟫_ℂ - ⟪B ψ, A ψ⟫_ℂ‖
      ≤ ‖⟪A ψ, B ψ⟫_ℂ‖ + ‖⟪B ψ, A ψ⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖A ψ‖ * ‖B ψ‖ + ‖B ψ‖ * ‖A ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * (‖A ψ‖ * ‖B ψ‖) := by ring

/-- **Main theorem (T2).**  Operator uncertainty inequality for the commutator of two
self-adjoint operators: `‖⟪ψ, (A*B - B*A) ψ⟫‖ ≤ ‖Aψ‖ ^ 2 + ‖Bψ‖ ^ 2`.

(With `Complex.abs` read as the complex modulus, i.e. the norm `‖·‖`; see the header.) -/
theorem abs_inner_commutator_le
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : E) (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, (A * B - B * A) ψ⟫_ℂ‖ ≤ ‖A ψ‖ ^ 2 + ‖B ψ‖ ^ 2 := by
  -- The normalization `‖ψ‖ = 1` is recorded for compatibility with the physics
  -- statement; the bound below does not actually need it.
  have hψ₁ : ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
  refine le_trans (abs_inner_commutator_le_two_mul A B hA hB ψ) ?_
  nlinarith [sq_nonneg (‖A ψ‖ - ‖B ψ‖)]

/-- Real-part form of the main theorem: the same bound for the (modulus of the) real
part of the commutator expectation, i.e. the version an experimenter measures. -/
theorem abs_re_inner_commutator_le
    (A B : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (ψ : E) (hψ : ‖ψ‖ = 1) :
    |(⟪ψ, (A * B - B * A) ψ⟫_ℂ).re| ≤ ‖A ψ‖ ^ 2 + ‖B ψ‖ ^ 2 :=
  le_trans (Complex.abs_re_le_norm _) (abs_inner_commutator_le A B hA hB ψ hψ)

/-- The inequality in "sum of squares dominates twice the product" form, the arithmetic
core of the AM–GM step. -/
theorem two_mul_le_sq_add_sq (x y : ℝ) : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

end NullConeGravity

#print axioms NullConeGravity.abs_inner_commutator_le
#print axioms NullConeGravity.abs_re_inner_commutator_le
#print axioms NullConeGravity.abs_inner_commutator_le_two_mul
#print axioms NullConeGravity.inner_commutator_eq
