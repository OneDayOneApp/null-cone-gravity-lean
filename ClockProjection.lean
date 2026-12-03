import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Clock readings and allowed sectors

On a finite-dimensional complex Hilbert space, a self-adjoint clock operator is
diagonalized by an orthonormal eigenbasis. For a set `S` of allowed readings we
take the span of the clock eigenvectors whose eigenvalues lie in `S`; its
orthogonal projection is the spectral projection onto the allowed sector. The
sector is nonzero as soon as one eigenvalue lies in `S`.

This supplies the finite-dimensional model of the gravitational-clock
projection used in §5.1–5.3, before the infinite-dimensional limit is taken.
-/

namespace NullConeGravity

open scoped InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [CompleteSpace E]

/-- The orthonormal eigenbasis of a self-adjoint clock operator. -/
noncomputable def clockBasis (clock : Module.End ℂ E) (hclock : clock.IsSymmetric) :
    OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E :=
  hclock.eigenvectorBasis rfl

/-- The real eigenvalue attached to a clock eigenbasis vector. -/
noncomputable def clockEigenvalue (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (i : Fin (Module.finrank ℂ E)) : ℝ :=
  hclock.eigenvalues rfl i

omit [CompleteSpace E] in
/-- A clock eigenbasis vector is an eigenvector with the corresponding eigenvalue. -/
theorem clockBasis_apply (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (i : Fin (Module.finrank ℂ E)) :
    clock (clockBasis clock hclock i) =
      (clockEigenvalue clock hclock i : ℂ) • clockBasis clock hclock i :=
  hclock.apply_eigenvectorBasis rfl i

/-- The allowed sector for readings in `S`: the span of the clock eigenvectors
whose eigenvalues lie in `S`. -/
noncomputable def clockSector (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) : Submodule ℂ E :=
  Submodule.span ℂ {v : E | ∃ i : Fin (Module.finrank ℂ E),
    clockEigenvalue clock hclock i ∈ S ∧ v = clockBasis clock hclock i}

omit [CompleteSpace E] in
/-- A clock eigenvector with allowed reading lies in the allowed sector. -/
theorem clockBasis_mem_clockSector (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    {S : Set ℝ} {i : Fin (Module.finrank ℂ E)}
    (hi : clockEigenvalue clock hclock i ∈ S) :
    clockBasis clock hclock i ∈ clockSector clock hclock S :=
  Submodule.subset_span ⟨i, hi, rfl⟩

omit [CompleteSpace E] in
/-- The allowed sector is nonzero whenever one clock eigenvalue lies in the
allowed reading window. -/
theorem clockSector_ne_bot (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    {S : Set ℝ} (h : ∃ i : Fin (Module.finrank ℂ E),
      clockEigenvalue clock hclock i ∈ S) :
    clockSector clock hclock S ≠ ⊥ := by
  obtain ⟨i, hi⟩ := h
  intro hbot
  have hmem : clockBasis clock hclock i ∈ clockSector clock hclock S :=
    clockBasis_mem_clockSector clock hclock hi
  rw [hbot, Submodule.mem_bot] at hmem
  exact (clockBasis clock hclock).orthonormal.ne_zero i hmem

/-- The spectral projection onto the allowed clock sector. -/
noncomputable def clockProjection (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) : E →L[ℂ] E :=
  (clockSector clock hclock S).starProjection

/-- The clock projection is self-adjoint. -/
theorem clockProjection_isSelfAdjoint (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) : IsSelfAdjoint (clockProjection clock hclock S) :=
  isSelfAdjoint_starProjection _

omit [CompleteSpace E] in
omit [CompleteSpace E] in
/-- The clock projection fixes the allowed sector pointwise. -/
theorem clockProjection_apply_self (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    {S : Set ℝ} {x : E} (hx : x ∈ clockSector clock hclock S) :
    clockProjection clock hclock S x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

omit [CompleteSpace E] in
/-- The clock projection annihilates the orthogonal complement of the allowed
sector. -/
theorem clockProjection_apply_eq_zero (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    {S : Set ℝ} {x : E} (hx : x ∈ (clockSector clock hclock S)ᗮ) :
    clockProjection clock hclock S x = 0 := by
  rw [clockProjection, Submodule.starProjection_apply]
  simpa using congrArg Subtype.val
    (Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hx)

omit [CompleteSpace E] in
/-- The clock projection is idempotent. -/
theorem clockProjection_mul_self (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) :
    clockProjection clock hclock S * clockProjection clock hclock S =
      clockProjection clock hclock S :=
  (Submodule.isIdempotentElem_starProjection (K := clockSector clock hclock S)).eq

omit [CompleteSpace E] in
/-- The range of the clock projection is exactly the allowed sector. -/
theorem range_clockProjection (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) :
    (clockProjection clock hclock S).range = clockSector clock hclock S :=
  Submodule.range_starProjection _

omit [CompleteSpace E] in
/-- The allowed sector of a nonzero clock reading is carried by a nonzero
spectral projection. -/
theorem clockProjection_ne_zero (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    {S : Set ℝ} (h : ∃ i : Fin (Module.finrank ℂ E),
      clockEigenvalue clock hclock i ∈ S) :
    clockProjection clock hclock S ≠ 0 := by
  intro hzero
  apply clockSector_ne_bot clock hclock h
  rw [← range_clockProjection clock hclock S, hzero]
  simp

omit [CompleteSpace E] in
/-- The clock preserves the allowed sector. -/
theorem clockSector_invariant (clock : Module.End ℂ E) (hclock : clock.IsSymmetric)
    (S : Set ℝ) {x : E} (hx : x ∈ clockSector clock hclock S) :
    clock x ∈ clockSector clock hclock S := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro v ⟨i, hi, rfl⟩
    rw [clockBasis_apply clock hclock i]
    exact Submodule.smul_mem _ _ (clockBasis_mem_clockSector clock hclock hi)
  · simp
  · intro x y _ _ hx' hy'
    simpa only [map_add] using Submodule.add_mem (clockSector clock hclock S) hx' hy'
  · intro c x _ hx'
    simpa only [map_smul] using Submodule.smul_mem (clockSector clock hclock S) c hx'

end NullConeGravity

#print axioms NullConeGravity.clockProjection_isSelfAdjoint
#print axioms NullConeGravity.clockProjection_mul_self
#print axioms NullConeGravity.clockProjection_ne_zero
#print axioms NullConeGravity.clockSector_invariant
#print axioms NullConeGravity.clockProjection_apply_self
#print axioms NullConeGravity.clockProjection_apply_eq_zero
