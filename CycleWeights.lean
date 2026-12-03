import AreaCycles
import NullConeGravity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace NullConeGravity

/-- The finite cut weight estimate in §5.3. A union of r-element cycles with
at most one exceptional label per cycle has exceptional weight at most
the total weight times the upper-to-lower weight ratio divided by r.
The cross-multiplied form also holds for an empty cut. -/
theorem exceptional_weight_le
    {ι : Type*} (total exceptional : Finset ι) (weight : ι → ℝ)
    {r n : ℕ} {lower upper : ℝ}
    (hlower : ∀ i ∈ total, lower ≤ weight i)
    (hupper : ∀ i ∈ exceptional, weight i ≤ upper)
    (hlower_nonneg : 0 ≤ lower) (hupper_nonneg : 0 ≤ upper)
    (htotal : total.card = r * n) (hexceptional : exceptional.card ≤ n) :
    (r : ℝ) * lower * (∑ i ∈ exceptional, weight i) ≤
      upper * (∑ i ∈ total, weight i) := by
  have hbad : (∑ i ∈ exceptional, weight i) ≤ (n : ℝ) * upper := by
    calc
      (∑ i ∈ exceptional, weight i) ≤ ∑ _i ∈ exceptional, upper :=
        Finset.sum_le_sum hupper
      _ = (exceptional.card : ℝ) * upper := by simp
      _ ≤ (n : ℝ) * upper :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hexceptional) hupper_nonneg
  have hgood : (r : ℝ) * (n : ℝ) * lower ≤ ∑ i ∈ total, weight i := by
    calc
      (r : ℝ) * (n : ℝ) * lower = ∑ _i ∈ total, lower := by simp [htotal]
      _ ≤ ∑ i ∈ total, weight i := Finset.sum_le_sum hlower
  calc
    (r : ℝ) * lower * (∑ i ∈ exceptional, weight i) ≤
        (r : ℝ) * lower * ((n : ℝ) * upper) :=
      mul_le_mul_of_nonneg_left hbad (mul_nonneg (Nat.cast_nonneg r) hlower_nonneg)
    _ = upper * ((r : ℝ) * (n : ℝ) * lower) := by ring
    _ ≤ upper * (∑ i ∈ total, weight i) := mul_le_mul_of_nonneg_left hgood hupper_nonneg

end NullConeGravity

#print axioms NullConeGravity.exceptional_weight_le

namespace NullConeGravity

open scoped Finset

/-- A finite set of complete cycles has the exceptional-weight bound whenever
projection to the cycle label is injective on exceptional positions. -/
theorem exceptional_weight_le_on_cycles
    {κ : Type*} {r : ℕ} (cuts : Finset κ) (bad : κ × Fin r → Prop)
    [DecidablePred bad] (weight : κ × Fin r → ℝ) {lower upper : ℝ}
    (hunique : ∀ k a b, bad (k, a) → bad (k, b) → a = b)
    (hlower : ∀ i, lower ≤ weight i) (hupper : ∀ i, bad i → weight i ≤ upper)
    (hlower_nonneg : 0 ≤ lower) (hupper_nonneg : 0 ≤ upper) :
    let labels := cuts ×ˢ (Finset.univ : Finset (Fin r))
    (r : ℝ) * lower * (∑ i ∈ labels.filter bad, weight i) ≤
      upper * (∑ i ∈ labels, weight i) := by
  dsimp only
  apply exceptional_weight_le (n := cuts.card)
  · exact fun i _ => hlower i
  · exact fun i hi => hupper i (Finset.mem_filter.mp hi).2
  · exact hlower_nonneg
  · exact hupper_nonneg
  · simp [Finset.card_product, Nat.mul_comm]
  · apply Finset.card_le_card_of_injOn Prod.fst
    · intro i hi
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).1
    · rintro ⟨k, a⟩ ha ⟨l, b⟩ hb (hkl : k = l)
      subst l
      have hab := hunique k a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
      exact congrArg (Prod.mk k) hab

end NullConeGravity

#print axioms NullConeGravity.exceptional_weight_le_on_cycles

namespace NullConeGravity

open scoped Finset

universe u

/-- The area-band and cycle constructions supply a uniform exceptional-weight
bound on every finite union of complete cycles. -/
theorem exists_area_cycles_with_weight_bound
    {ι κ : Type u} [Infinite ι] [Finite κ] [DecidableEq κ]
    (band : ι → κ) (r : ℕ) (weight : ι → ℝ) {lower upper : ℝ}
    (hlower : ∀ i, lower ≤ weight i) (hupper : ∀ i, weight i ≤ upper)
    (hlower_nonneg : 0 ≤ lower) (hupper_nonneg : 0 ≤ upper) :
    ∃ (k : κ) (e : ι ≃ ι × Fin (r + 2)), ∀ cuts : Finset ι,
      let labels := cuts ×ˢ (Finset.univ : Finset (Fin (r + 2)))
      let outside := labels.filter (fun i => band (e.symm i) ≠ k)
      ((r + 2 : ℕ) : ℝ) * lower * (∑ i ∈ outside, weight (e.symm i)) ≤
        upper * (∑ i ∈ labels, weight (e.symm i)) := by
  obtain ⟨k, hk⟩ := exists_area_band_cardinal_eq band
  obtain ⟨e, he⟩ := exists_area_cycle_coordinates {i | band i = k} hk r
  refine ⟨k, e, fun cuts => ?_⟩
  apply exceptional_weight_le_on_cycles cuts (fun i => band (e.symm i) ≠ k)
    (fun i => weight (e.symm i)) ?_ (fun i => hlower _) (fun i _ => hupper _)
    hlower_nonneg hupper_nonneg
  intro row a b ha hb
  have ha₀ : a = 0 := by
    simpa only [Equiv.apply_symm_apply] using he (e.symm (row, a)) ha
  have hb₀ : b = 0 := by
    simpa only [Equiv.apply_symm_apply] using he (e.symm (row, b)) hb
  exact ha₀.trans hb₀.symm

end NullConeGravity

#print axioms NullConeGravity.exists_area_cycles_with_weight_bound
