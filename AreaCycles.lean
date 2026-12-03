import Mathlib.SetTheory.Cardinal.Arithmetic

namespace NullConeGravity

open Set
open scoped Cardinal

set_option autoImplicit false

/-- Arrange all basis labels in blocks of length (r+2). Each block has at
most one label outside the chosen area band, in slot zero. -/
theorem exists_area_cycle_coordinates
    {ι : Type*} [Infinite ι] (band : Set ι) (hband : #band = #ι) (r : ℕ) :
    ∃ e : ι ≃ ι × Fin (r + 2), ∀ x ∉ band, (e x).2 = 0 := by
  classical
  let place : (bandᶜ : Set ι) → ι × Fin (r + 2) := fun x => (x, 0)
  have hplace : Function.Injective place := fun x y h =>
    Subtype.ext (congrArg Prod.fst h)
  let reserved := range place
  let freeRow : ι → (reservedᶜ : Set (ι × Fin (r + 2))) :=
    fun x => ⟨(x, 1), by
      rintro ⟨y, hy⟩
      have h : (0 : Fin (r + 2)) = 1 := congrArg Prod.snd hy
      exact zero_ne_one h⟩
  have hfree : Function.Injective freeRow := fun x y h =>
    congrArg (fun a => a.val.1) h
  have hprod : #(ι × Fin (r + 2)) = #ι := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_fin, Cardinal.lift_natCast]
    exact Cardinal.mul_eq_left (Cardinal.aleph0_le_mk ι)
      (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk ι)) (by simp)
  have hfreeCard : #(reservedᶜ : Set (ι × Fin (r + 2))) = #ι :=
    le_antisymm (hprod ▸ Cardinal.mk_le_of_injective Subtype.val_injective)
      (Cardinal.mk_le_of_injective hfree)
  let fill := Classical.choice (Cardinal.eq.mp (hband.trans hfreeCard.symm))
  let e := (Equiv.Set.sumCompl bandᶜ).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective place hplace)
      ((Equiv.setCongr (compl_compl band)).trans fill)).trans (Equiv.Set.sumCompl reserved))
  refine ⟨e, ?_⟩
  intro x hx
  simp [e, Equiv.Set.sumCompl_symm_apply_of_mem (s := bandᶜ) hx, place]

end NullConeGravity

#print axioms NullConeGravity.exists_area_cycle_coordinates
