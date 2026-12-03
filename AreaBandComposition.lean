import AreaPartition
import NullConeGravity
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace NullConeGravity

universe u

variable {ι : Type u} [Infinite ι]

/-- T4: a bounded area family on an infinite index type admits a finite band
partition of prescribed width whose centers stay inside `[a, b]`, together with
an area band carrying the full cardinality of the index type.

This connects `exists_finite_area_partition` (finitely many bands, uniform
approximation error `≤ width`) with `exists_area_band_cardinal_eq` (the
cardinal pigeonhole principle for a map into a finite type).

The codomain `Fin n` lives in `Type 0` while `ι` may live in an arbitrary
universe.  The proof transports the band map through `ULift.{u,0} (Fin n)`,
applies the cardinality theorem there, and transports the fiber-set equality
back; the final statement is in the original universe and codomain. -/
theorem exists_area_band_cardinal_eq_of_partition
    (area : ι → ℝ) {a b width : ℝ} (hab : a ≤ b) (hw : 0 < width)
    (ha : ∀ i, a ≤ area i) (hb : ∀ i, area i ≤ b) :
    ∃ (n : ℕ) (band : ι → Fin n) (center : Fin n → ℝ) (k : Fin n),
      (∀ j, a ≤ center j ∧ center j ≤ b) ∧
      (∀ i, (area i - center (band i))^2 ≤ width^2) ∧
      Cardinal.mk {i : ι | band i = k} = Cardinal.mk ι := by
  obtain ⟨n, band, center, hc, herr, -⟩ :=
    exists_finite_area_partition area hab hw ha hb
  -- `Fin n` is a type in `Type 0`, whereas `ι` lives in an arbitrary universe
  -- `u`. Since `exists_area_band_cardinal_eq` requires both the domain and the
  -- codomain in the *same* universe, we transport the band map along
  -- `ULift` (whose `Cardinal.mk` is universe `u`), apply the pigeonhole
  -- principle there, and transfer the cardinal statement back.
  let band' : ι → ULift.{u, 0} (Fin n) := fun i => ULift.up (band i)
  obtain ⟨k', hk'⟩ := exists_area_band_cardinal_eq band'
  refine ⟨n, band, center, k'.down, hc, herr, ?_⟩
  have hset : {i : ι | band i = k'.down} = {i : ι | band' i = k'} := by
    ext i
    dsimp only [band']
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [h]
    · intro h
      exact congrArg ULift.down h
  rw [hset]
  exact hk'

end NullConeGravity

#print axioms NullConeGravity.exists_area_band_cardinal_eq_of_partition
