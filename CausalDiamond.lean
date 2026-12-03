import CycleWeights
import CutProjections

open Filter
open scoped BigOperators Finset Topology

namespace NullConeGravity

universe u

/-- Conditional form of §5.3. The sign condition packages the boost estimate
for cuts with sufficiently little weight outside one area band. The gluing
condition says the amplitude respects strong convergence of the cut net. -/
theorem finiteDimensional_of_cycle_gluing
    {ι κ : Type u} [DecidableEq ι] [Finite κ] [DecidableEq κ]
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (b : HilbertBasis ι 𝕜 E) (band : ι → κ) (weight : ι → ℝ)
    {lower upper tolerance : ℝ} (hlower : ∀ i, lower ≤ weight i)
    (hupper : ∀ i, weight i ≤ upper) (hlower_pos : 0 < lower)
    (hupper_nonneg : 0 ≤ upper) (htol : 0 < tolerance)
    (amplitude : (E →L[𝕜] E) → ℝ)
    (hpos : 0 < amplitude (ContinuousLinearMap.id 𝕜 E))
    (hglue : ∀ P : Finset ι → (E →L[𝕜] E),
      (∀ cuts, LipschitzWith 1 (P cuts)) →
      (∀ x : E, Tendsto (fun cuts => P cuts x) atTop (𝓝 x)) →
      Tendsto (fun cuts => amplitude (P cuts)) atTop
        (𝓝 (amplitude (ContinuousLinearMap.id 𝕜 E))))
    (hsign : ∀ (k : κ) (r : ℕ) (e : ι ≃ ι × Fin (r + 2)) (cuts : Finset ι),
      let labels := cuts ×ˢ (Finset.univ : Finset (Fin (r + 2)))
      let outside := labels.filter (fun i => band (e.symm i) ≠ k)
      (∑ i ∈ outside, weight (e.symm i)) ≤ tolerance * (∑ i ∈ labels, weight (e.symm i)) →
      amplitude (finiteBasisProjection b (cuts.biUnion (productBasisBlock (r + 2) e))) ≤ 0) :
    Module.Finite 𝕜 E := by
  suffices hι : Finite ι by
    let _ := Fintype.ofFinite ι
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  by_contra hinf
  let _ : Infinite ι := not_finite_iff_infinite.mp hinf
  obtain ⟨r, hr⟩ := exists_nat_ge (upper / (tolerance * lower))
  have hu : upper ≤ tolerance * lower * ((r + 2 : ℕ) : ℝ) := by
    have hcast : (r : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r 2
    have h := (div_le_iff₀ (mul_pos htol hlower_pos)).mp (hr.trans hcast)
    simpa only [mul_comm (((r + 2 : ℕ) : ℝ))] using h
  obtain ⟨k, e, he⟩ := exists_area_cycles_with_weight_bound band r weight hlower hupper
    hlower_pos.le hupper_nonneg
  let P (cuts : Finset ι) := finiteBasisProjection b (cuts.biUnion (productBasisBlock (r + 2) e))
  have hcontract (cuts : Finset ι) : LipschitzWith 1 (P cuts) :=
    finiteBasisProjection_lipschitz b _
  have hlimit := hglue P hcontract (productBasisProjection_tendsto e b)
  have hnonpos : ∀ cuts, amplitude (P cuts) ≤ 0 := by
    intro cuts
    apply hsign k r e cuts
    let labels := cuts ×ˢ (Finset.univ : Finset (Fin (r + 2)))
    let outside := labels.filter (fun i => band (e.symm i) ≠ k)
    have htot : 0 ≤ ∑ i ∈ labels, weight (e.symm i) :=
      Finset.sum_nonneg fun i _ => hlower_pos.le.trans (hlower _)
    have hlen : 0 < ((r + 2 : ℕ) : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ (mul_pos hlen hlower_pos)
    calc
      ((r + 2 : ℕ) : ℝ) * lower * (∑ i ∈ outside, weight (e.symm i)) ≤
          upper * (∑ i ∈ labels, weight (e.symm i)) := he cuts
      _ ≤ (tolerance * lower * ((r + 2 : ℕ) : ℝ)) * (∑ i ∈ labels, weight (e.symm i)) :=
        mul_le_mul_of_nonneg_right hu htot
      _ = ((r + 2 : ℕ) : ℝ) * lower * (tolerance * (∑ i ∈ labels, weight (e.symm i))) := by
        ring
  exact (not_lt_of_ge (le_of_tendsto hlimit (Eventually.of_forall hnonpos))) hpos

end NullConeGravity

#print axioms NullConeGravity.finiteDimensional_of_cycle_gluing
