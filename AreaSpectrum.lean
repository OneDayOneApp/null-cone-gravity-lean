import Mathlib.LinearAlgebra.Eigenspace.Charpoly

namespace NullConeGravity

/-- The spectral counting conclusion of §5.3 once the area operator is
realized as an endomorphism of the finite-dimensional sector. -/
theorem finite_area_spectrum_bounds
    {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module.Finite 𝕜 E] (area : Module.End 𝕜 E) :
    ∃ values : Finset 𝕜, (↑values : Set 𝕜) = spectrum 𝕜 area ∧
      values.card ≤ Module.finrank 𝕜 E ∧
      ∀ a, Module.finrank 𝕜 (area.eigenspace a) ≤ Module.finrank 𝕜 E := by
  classical
  refine ⟨area.charpoly.roots.toFinset, ?_, ?_, fun a => (area.eigenspace a).finrank_le⟩
  · ext a
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots area.charpoly_monic.ne_zero, area.mem_spectrum_iff_isRoot_charpoly]
  · rw [← area.charpoly_natDegree]
    apply Polynomial.card_le_degree_of_subset_roots
    intro a ha
    exact Multiset.mem_toFinset.mp ha

end NullConeGravity

#print axioms NullConeGravity.finite_area_spectrum_bounds
