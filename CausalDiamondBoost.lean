import BoostEstimate
import CausalDiamond
import GluingContinuity

open Filter
open scoped BigOperators Finset InnerProductSpace Topology

namespace NullConeGravity

/-- An unnormalized finite-cut version of the scalar bound. A zero weight cut
gives zero unnormalized amplitude without requiring normalization. -/
theorem cut_amplitude_nonpos_of_band
    {ι : Type*} (cut : Finset ι) (out : ι → Prop) [DecidablePred out]
    (weight offset : ι → ℝ) {width radius q observed factor tolerance δ : ℝ}
    (hw : ∀ i ∈ cut, 0 ≤ weight i)
    (hmass : (∑ i ∈ cut.filter out, weight i) ≤ q * (∑ i ∈ cut, weight i))
    (hin : ∀ i ∈ cut, ¬ out i → (offset i)^2 ≤ width^2)
    (hout : ∀ i ∈ cut, out i → (offset i)^2 ≤ radius^2)
    (hfactor : 0 ≤ factor) (htolerance : 0 ≤ tolerance)
    (hboost : |observed| ≤ factor *
      Real.sqrt (∑ i ∈ cut, (weight i / (∑ j ∈ cut, weight j)) * (offset i)^2))
    (hmoment : width^2 + radius^2 * q ≤ tolerance^2)
    (hbudget : factor * tolerance ≤ δ / 2) :
    (∑ i ∈ cut, weight i) * (observed - δ / 2) ≤ 0 := by
  let mass := ∑ i ∈ cut, weight i
  have hm : 0 ≤ mass := Finset.sum_nonneg hw
  rcases hm.eq_or_lt with hz | hp
  · change mass * (observed - δ / 2) ≤ 0
    simp [← hz]
  · have hnorm : ∑ i ∈ cut, weight i / mass = 1 := by
      rw [← Finset.sum_div]
      exact div_self hp.ne'
    have hmass' : (∑ i ∈ cut.filter out, weight i / mass) ≤ q := by
      rw [← Finset.sum_div, div_le_iff₀ hp]
      exact hmass
    have hobs := abs_cut_boost_le_half_of_band cut out (fun i => weight i / mass)
      offset (fun i hi => div_nonneg (hw i hi) hm) hnorm hmass' hin hout
      hfactor htolerance hboost hmoment hbudget
    exact mul_nonpos_of_nonneg_of_nonpos hm
      (sub_nonpos.mpr ((le_abs_self observed).trans hobs))

/-- A strict gap in the moment budget leaves room for positive outside-band mass. -/
theorem exists_positive_outside_budget {width radius tolerance : ℝ}
    (hgap : width^2 < tolerance^2) :
    ∃ q : ℝ, 0 < q ∧ width^2 + radius^2 * q ≤ tolerance^2 := by
  let d := tolerance^2 - width^2
  have hd : 0 < d := sub_pos.mpr hgap
  have hr : 0 < radius^2 + 1 := by positivity
  let q := d / (radius^2 + 1)
  have hq : 0 < q := div_pos hd hr
  have h : radius^2 * q ≤ (radius^2 + 1) * q :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hq.le
  have hqmul : (radius^2 + 1) * q = d := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hr.ne'
  refine ⟨q, hq, ?_⟩
  rw [hqmul] at h
  dsimp [d] at h
  linarith

universe u

/-- A conditional form of the finite-dimensionality argument that accepts
the moment and uncut error budgets directly. The two amplitude representation
hypotheses identify the analytic model with the cut and uncut preparations. -/
theorem finiteDimensional_of_boost_budgets
    {ι κ : Type u} [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {𝕜 E J : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : HilbertBasis ι 𝕜 E) (band : ι → κ) (weight : ι → ℝ)
    (offset : κ → ι → ℝ) (v w : J → E)
    (hsum : Summable (fun j => ‖v j‖ * ‖w j‖))
    {lower upper width radius factor tolerance δ uncutBoost uncutWeight remainder : ℝ}
    (hlower : ∀ i, lower ≤ weight i) (hupper : ∀ i, weight i ≤ upper)
    (hlower_pos : 0 < lower) (hupper_nonneg : 0 ≤ upper)
    (hin : ∀ k i, band i = k → (offset k i)^2 ≤ width^2)
    (hout : ∀ k i, band i ≠ k → (offset k i)^2 ≤ radius^2)
    (hfactor : 0 ≤ factor) (htolerance : 0 ≤ tolerance)
    (hgap : width^2 < tolerance^2) (hbudget : factor * tolerance ≤ δ / 2)
    (hδ : 0 < δ) (huncutWeight : 0 < uncutWeight)
    (herror : (uncutBoost - δ)^2 ≤ remainder) (hremainder : remainder < (δ / 2)^2)
    (huncut : (∑' j, RCLike.re ⟪v j, w j⟫_𝕜) = uncutWeight * (uncutBoost - δ / 2))
    (hcut : ∀ (k : κ) (r : ℕ) (e : ι ≃ ι × Fin (r + 2)) (cuts : Finset ι),
      let labels := cuts ×ˢ (Finset.univ : Finset (Fin (r + 2)))
      let P := finiteBasisProjection b (cuts.biUnion (productBasisBlock (r + 2) e))
      let mass := ∑ i ∈ labels, weight (e.symm i)
      ∃ observed : ℝ,
        (∑' j, RCLike.re ⟪v j, P (w j)⟫_𝕜) = mass * (observed - δ / 2) ∧
        |observed| ≤ factor * Real.sqrt
          (∑ i ∈ labels, (weight (e.symm i) / mass) * (offset k (e.symm i))^2)) :
    Module.Finite 𝕜 E := by
  let A (P : E →L[𝕜] E) : ℝ := ∑' j, RCLike.re ⟪v j, P (w j)⟫_𝕜
  obtain ⟨q, hq, hmoment⟩ := exists_positive_outside_budget (radius := radius) hgap
  have hpos : 0 < A (ContinuousLinearMap.id 𝕜 E) := by
    change 0 < ∑' j, RCLike.re ⟪v j, w j⟫_𝕜
    rw [huncut]
    exact mul_pos huncutWeight (sub_pos.mpr (half_lt_uncut_boost hδ herror hremainder))
  apply finiteDimensional_of_cycle_gluing b band weight hlower hupper hlower_pos
    hupper_nonneg hq A hpos
  · intro P hcontract hstrong
    exact tendsto_summed_matrix_coefficients P v w hsum hcontract hstrong
  · intro k r e cuts
    dsimp only
    intro hmass
    obtain ⟨observed, hamp, hboost⟩ := hcut k r e cuts
    change (∑' j, RCLike.re
      ⟪v j, finiteBasisProjection b (cuts.biUnion (productBasisBlock (r + 2) e)) (w j)⟫_𝕜) ≤ 0
    rw [hamp]
    exact cut_amplitude_nonpos_of_band _ (fun i => band (e.symm i) ≠ k)
      (fun i => weight (e.symm i)) (fun i => offset k (e.symm i))
      (fun i _ => hlower_pos.le.trans (hlower _)) hmass
      (fun i _ hi => hin k (e.symm i) (not_not.mp hi))
      (fun i _ hi => hout k (e.symm i) hi)
      hfactor htolerance hboost hmoment hbudget

end NullConeGravity

#print axioms NullConeGravity.finiteDimensional_of_boost_budgets
