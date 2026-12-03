import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.Tannery

open Filter
open scoped InnerProductSpace Topology

namespace NullConeGravity

/-- A real amplitude represented by a normally summable family of vector
matrix coefficients is continuous along strongly convergent nets of
contractions. The representation and summability are hypotheses. -/
theorem tendsto_summed_matrix_coefficients
    {I J 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {l : Filter I} (P : I → E →L[𝕜] E) (v w : J → E)
    (hsum : Summable (fun j => ‖v j‖ * ‖w j‖))
    (hcontract : ∀ i, LipschitzWith 1 (P i))
    (hstrong : ∀ x, Tendsto (fun i => P i x) l (𝓝 x)) :
    Tendsto (fun i => ∑' j, RCLike.re ⟪v j, P i (w j)⟫_𝕜) l
      (𝓝 (∑' j, RCLike.re ⟪v j, w j⟫_𝕜)) := by
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro j
    have hv : Tendsto (fun _ : I => v j) l (𝓝 (v j)) := tendsto_const_nhds
    exact (RCLike.continuous_re.tendsto _).comp (hv.inner (𝕜 := 𝕜) (hstrong (w j)))
  · exact Eventually.of_forall fun i j => by
      have hw : ‖P i (w j)‖ ≤ ‖w j‖ := by
        simpa only [map_zero, dist_zero_right, NNReal.coe_one, one_mul] using
          (hcontract i).dist_le_mul (w j) 0
      calc
        ‖RCLike.re ⟪v j, P i (w j)⟫_𝕜‖ ≤ ‖⟪v j, P i (w j)⟫_𝕜‖ := by
          rw [Real.norm_eq_abs]
          exact RCLike.abs_re_le_norm _
        _ ≤ ‖v j‖ * ‖P i (w j)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v j‖ * ‖w j‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)

end NullConeGravity

#print axioms NullConeGravity.tendsto_summed_matrix_coefficients
