import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped BigOperators InnerProductSpace

namespace NullConeGravity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A bounded observable's quadratic expectation is Lipschitz on unit vectors. -/
theorem norm_expectation_sub_le (A : E →L[ℂ] E) (x y : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ‖ ≤ 2 * ‖A‖ * ‖x - y‖ := by
  have hd : ⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ =
      ⟪x - y, A x⟫_ℂ + ⟪y, A (x - y)⟫_ℂ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    abel
  rw [hd]
  calc
    _ ≤ ‖⟪x - y, A x⟫_ℂ‖ + ‖⟪y, A (x - y)⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖x - y‖ * (‖A‖ * ‖x‖) + ‖y‖ * (‖A‖ * ‖x - y‖) :=
      add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _)))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (A.le_opNorm (x - y)) (norm_nonneg _)))
    _ = _ := by rw [hx, hy]; ring

private theorem orthonormal_sum_norm_sq {ι : Type*} {v : ι → E}
    (hv : Orthonormal ℂ v) (s : Finset ι) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ E, hv.inner_sum c c s]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Complex.re (star (c i) * c i) = _
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Finite-cut expectation bound underlying (5.37), for an orthonormal
spectral family and normalized coefficients. The area offsets are measured
from the band center, so the common phase has already been removed. -/
theorem norm_phase_expectation_sub_le {ι : Type*} {v : ι → E}
    (hv : Orthonormal ℂ v) (s : Finset ι) (c : ι → ℂ)
    (hc : ∑ i ∈ s, ‖c i‖ ^ 2 = 1) (offset : ι → ℝ) (t : ℝ) (A : E →L[ℂ] E) :
    let x := ∑ i ∈ s, (Complex.exp (Complex.I * ((t * offset i : ℝ) : ℂ)) * c i) • v i
    let y := ∑ i ∈ s, c i • v i
    ‖⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ‖ ≤
      2 * ‖A‖ * (|t| * Real.sqrt (∑ i ∈ s, ‖c i‖ ^ 2 * (offset i)^2)) := by
  dsimp only
  let p (i : ι) := Complex.exp (Complex.I * ((t * offset i : ℝ) : ℂ))
  let x := ∑ i ∈ s, (p i * c i) • v i
  let y := ∑ i ∈ s, c i • v i
  change ‖⟪x, A x⟫_ℂ - ⟪y, A y⟫_ℂ‖ ≤ _
  have hy : ‖y‖ = 1 := by
    have h := orthonormal_sum_norm_sq hv s c
    change ‖y‖ ^ 2 = _ at h
    rw [hc] at h
    nlinarith [norm_nonneg y]
  have hx : ‖x‖ = 1 := by
    have h := orthonormal_sum_norm_sq hv s (fun i => p i * c i)
    change ‖x‖ ^ 2 = _ at h
    simp only [norm_mul, p, Complex.norm_exp_I_mul_ofReal, one_mul, hc] at h
    nlinarith [norm_nonneg x]
  apply (norm_expectation_sub_le A x y hx hy).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hdiff : x - y = ∑ i ∈ s, ((p i - 1) * c i) • v i := by
    simp [x, y, Finset.sum_sub_distrib, sub_mul, sub_smul]
  have hm : 0 ≤ ∑ i ∈ s, ‖c i‖ ^ 2 * (offset i)^2 := Finset.sum_nonneg fun _ _ => by positivity
  have hsquare : ‖x - y‖ ^ 2 ≤
      (|t| * Real.sqrt (∑ i ∈ s, ‖c i‖ ^ 2 * (offset i)^2)) ^ 2 := by
    rw [hdiff, orthonormal_sum_norm_sq hv, mul_pow, Real.sq_sqrt hm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hp : ‖p i - 1‖ ≤ |t| * |offset i| := by
      simpa only [p, Real.norm_eq_abs, abs_mul] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * offset i))
    have hp2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hp
    rw [norm_mul, mul_pow]
    calc
      _ ≤ (|t| * |offset i|)^2 * ‖c i‖^2 :=
        mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
      _ = _ := by rw [mul_pow, sq_abs (offset i)]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsquare

end NullConeGravity

#print axioms NullConeGravity.norm_phase_expectation_sub_le
