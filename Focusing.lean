import NullConeGravity

open Set

namespace NullConeGravity

set_option autoImplicit false

/-- In the normalization at a smooth vertex in §3.3, attaining a radius
requires at least as much affine parameter as in the shear-free case. -/
theorem radius_le_affineParameter
    {ρ v shearSq : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hρ : ∀ u ∈ Icc 0 T, HasDerivAt ρ (v u) u)
    (hv : ∀ u ∈ Icc 0 T, HasDerivAt v (-(ρ u * shearSq u / 2)) u)
    (hρnonneg : ∀ u ∈ Icc 0 T, 0 ≤ ρ u)
    (hs : ∀ u ∈ Icc 0 T, 0 ≤ shearSq u)
    (hvertex : ρ 0 = 0) (hnormalize : v 0 = 1) :
    ρ T ≤ T := by
  simpa only [hvertex, hnormalize, one_mul, zero_add] using
    radius_le_shear_free hT hρ hv hρnonneg hs

/-- Equation (3.25f) forces the radial derivative to stay nonpositive
after a turning point while the radius and shear square stay nonnegative. -/
theorem radius_deriv_nonpos_after_turning
    {ρ v shearSq : ℝ → ℝ} {u₀ u : ℝ} (hu : u₀ ≤ u)
    (hv : ∀ t ∈ Icc u₀ u, HasDerivAt v (-(ρ t * shearSq t / 2)) t)
    (hρnonneg : ∀ t ∈ Icc u₀ u, 0 ≤ ρ t)
    (hs : ∀ t ∈ Icc u₀ u, 0 ≤ shearSq t)
    (hturn : v u₀ = 0) :
    v u ≤ 0 := by
  have hanti : AntitoneOn v (Icc u₀ u) :=
    antitoneOn_of_deriv_nonpos (convex_Icc u₀ u)
      (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hm := interior_subset ht
        rw [(hv t hm).deriv]
        exact neg_nonpos.mpr (div_nonneg (mul_nonneg (hρnonneg t hm) (hs t hm)) (by norm_num)))
  simpa only [hturn] using hanti ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu

end NullConeGravity

#print axioms NullConeGravity.radius_le_affineParameter
#print axioms NullConeGravity.radius_deriv_nonpos_after_turning
