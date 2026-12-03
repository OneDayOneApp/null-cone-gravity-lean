import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace NullConeGravity

/-- The second-moment estimate in (D.25) for a finite cut. Weights are
normalized, and the total mass of labels outside the band is at most (q). -/
theorem band_second_moment_le
    {ι : Type*} (cut : Finset ι) (out : ι → Prop) [DecidablePred out]
    (weight offset : ι → ℝ) {width radius q : ℝ}
    (hw : ∀ i ∈ cut, 0 ≤ weight i)
    (hnorm : ∑ i ∈ cut, weight i = 1)
    (hmass : ∑ i ∈ cut.filter out, weight i ≤ q)
    (hin : ∀ i ∈ cut, ¬ out i → (offset i)^2 ≤ width^2)
    (hout : ∀ i ∈ cut, out i → (offset i)^2 ≤ radius^2) :
    ∑ i ∈ cut, weight i * (offset i)^2 ≤ width^2 + radius^2 * q := by
  have hterm : ∀ i ∈ cut, weight i * (offset i)^2 ≤
      weight i * width^2 + (if out i then weight i * radius^2 else 0) := by
    intro i hi
    by_cases ho : out i
    · rw [if_pos ho]
      exact (mul_le_mul_of_nonneg_left (hout i hi ho) (hw i hi)).trans
        (le_add_of_nonneg_left (mul_nonneg (hw i hi) (sq_nonneg width)))
    · rw [if_neg ho, add_zero]
      exact mul_le_mul_of_nonneg_left (hin i hi ho) (hw i hi)
  calc
    _ ≤ ∑ i ∈ cut, (weight i * width^2 + (if out i then weight i * radius^2 else 0)) :=
      Finset.sum_le_sum hterm
    _ = width^2 + (∑ i ∈ cut.filter out, weight i) * radius^2 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hnorm, one_mul,
        ← Finset.sum_filter, ← Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_comm (radius ^ 2) q]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hmass (sq_nonneg radius)) _

/-- The scalar implication from (5.37) and (D.25) to the cut side
of (5.42b), with an explicit tolerance for the second moment. -/
theorem abs_cut_boost_le_half
    {observed factor moment tolerance δ : ℝ}
    (hfactor : 0 ≤ factor) (htolerance : 0 ≤ tolerance)
    (hboost : |observed| ≤ factor * Real.sqrt moment)
    (hmoment : moment ≤ tolerance^2)
    (hbudget : factor * tolerance ≤ δ / 2) :
    |observed| ≤ δ / 2 := by
  have hsqrt : Real.sqrt moment ≤ tolerance := by
    simpa only [Real.sqrt_sq htolerance] using Real.sqrt_le_sqrt hmoment
  exact hboost.trans ((mul_le_mul_of_nonneg_left hsqrt hfactor).trans hbudget)

/-- Given the boost estimate (5.37), the moment budget derived from a finite
band cut suffices to prove the cut inequality in (5.42b). -/
theorem abs_cut_boost_le_half_of_band
    {ι : Type*} (cut : Finset ι) (out : ι → Prop) [DecidablePred out]
    (weight offset : ι → ℝ) {width radius q observed factor tolerance δ : ℝ}
    (hw : ∀ i ∈ cut, 0 ≤ weight i)
    (hnorm : ∑ i ∈ cut, weight i = 1)
    (hmass : ∑ i ∈ cut.filter out, weight i ≤ q)
    (hin : ∀ i ∈ cut, ¬ out i → (offset i)^2 ≤ width^2)
    (hout : ∀ i ∈ cut, out i → (offset i)^2 ≤ radius^2)
    (hfactor : 0 ≤ factor) (htolerance : 0 ≤ tolerance)
    (hboost : |observed| ≤ factor * Real.sqrt (∑ i ∈ cut, weight i * (offset i)^2))
    (hmoment_budget : width^2 + radius^2 * q ≤ tolerance^2)
    (hbudget : factor * tolerance ≤ δ / 2) :
    |observed| ≤ δ / 2 :=
  abs_cut_boost_le_half hfactor htolerance hboost
    ((band_second_moment_le cut out weight offset hw hnorm hmass hin hout).trans hmoment_budget)
    hbudget

/-- Once the squared remainder in (D.36) is below the required tolerance,
the uncut boost satisfies the strict side of (5.42b). -/
theorem half_lt_uncut_boost
    {observed δ remainder : ℝ} (hδ : 0 < δ)
    (herror : (observed - δ)^2 ≤ remainder)
    (hbudget : remainder < (δ / 2)^2) :
    δ / 2 < observed := by
  by_contra! h
  have hsq : (δ / 2)^2 ≤ (δ - observed)^2 :=
    (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  exact (not_lt_of_ge ((show (δ / 2)^2 ≤ (observed - δ)^2 by nlinarith).trans herror)) hbudget

end NullConeGravity

#print axioms NullConeGravity.band_second_moment_le
#print axioms NullConeGravity.abs_cut_boost_le_half
#print axioms NullConeGravity.half_lt_uncut_boost
#print axioms NullConeGravity.abs_cut_boost_le_half_of_band
