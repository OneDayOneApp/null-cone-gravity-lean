import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace NullConeGravity

/-- A bounded family of areas can be divided into finitely many bands of any
positive width. The band centers remain within the original area interval. -/
theorem exists_finite_area_partition {ι : Type*} (area : ι → ℝ)
    {a b width : ℝ} (hab : a ≤ b) (hw : 0 < width)
    (ha : ∀ i, a ≤ area i) (hb : ∀ i, area i ≤ b) :
    ∃ (n : ℕ) (band : ι → Fin n) (center : Fin n → ℝ),
      (∀ k, a ≤ center k ∧ center k ≤ b) ∧
      (∀ i, (area i - center (band i))^2 ≤ width^2) ∧
      (∀ k i, (area i - center k)^2 ≤ (b - a)^2) := by
  let t := (b - a) / width
  let n := Nat.floor t + 1
  let scaled (i : ι) := (area i - a) / width
  have hscaled (i : ι) : 0 ≤ scaled i := div_nonneg (sub_nonneg.mpr (ha i)) hw.le
  let band (i : ι) : Fin n :=
    ⟨Nat.floor (scaled i), Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (hb i) a) hw.le))⟩
  let center (k : Fin n) : ℝ := a + k.val * width
  have hc (k : Fin n) : a ≤ center k ∧ center k ≤ b := by
    have hk : (k.val : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hkt := hk.trans (Nat.floor_le (div_nonneg (sub_nonneg.mpr hab) hw.le))
    have hu : (k.val : ℝ) * width ≤ b - a := (le_div_iff₀ hw).mp hkt
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw.le)
    · dsimp [center]
      linarith
  refine ⟨n, band, center, hc, ?_, ?_⟩
  · intro i
    have hl : (Nat.floor (scaled i) : ℝ) * width ≤ area i - a :=
      (le_div_iff₀ hw).mp (Nat.floor_le (hscaled i))
    have hu : area i - a < ((Nat.floor (scaled i) : ℝ) + 1) * width :=
      (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (scaled i))
    have hnonneg : 0 ≤ area i - center (band i) := by
      dsimp [center, band]
      linarith
    have hle : area i - center (band i) ≤ width := by
      dsimp [center, band]
      nlinarith only [hu]
    exact pow_le_pow_left₀ hnonneg hle 2
  · intro k i
    have h : |area i - center k| ≤ b - a :=
      abs_le.mpr ⟨by linarith [ha i, (hc k).2], by linarith [hb i, (hc k).1]⟩
    rw [← sq_abs (area i - center k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

end NullConeGravity

#print axioms NullConeGravity.exists_finite_area_partition
