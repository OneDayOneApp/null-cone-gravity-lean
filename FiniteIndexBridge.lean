import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import TraceDimension

/-!
# Bridging Hilbert-basis index finiteness and finite dimensionality

`TraceDimension.lean` phrases its trace argument in terms of a Hilbert basis
`b : HilbertBasis ι ℂ E` and concludes `Finite ι`.  This file supplies the missing
bridge: for a complex Hilbert space `E` the index type of any Hilbert basis is
finite exactly when `E` is finite dimensional.  Consequently `Finite ι` in the
statements of `TraceDimension.lean` may be read as `FiniteDimensional ℂ E`.

Both directions are one-liners on top of Mathlib:

* `FiniteDimensional ℂ E → Finite ι`: the vectors `b i` are orthonormal, hence
  linearly independent (`Orthonormal.linearIndependent`), and a linearly
  independent family in a finite module is finite indexed
  (`LinearIndependent.finite`).
* `Finite ι → FiniteDimensional ℂ E`: for `[Fintype ι]` the Hilbert basis is an
  orthonormal basis (`HilbertBasis.toOrthonormalBasis`), whose underlying basis
  is finite indexed, giving finite dimensionality
  (`Module.Basis.finiteDimensional_of_finite`).
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace NullConeGravity

open scoped InnerProductSpace

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Index finiteness = finite dimensionality.**  For a Hilbert basis `b` of a
complex Hilbert space `E` indexed by `ι`, the space `E` is finite dimensional if
and only if `ι` is finite.

This is the bridge needed by `TraceDimension.lean`: `Finite ι` there is not an
extra hypothesis on the basis but is literally the finite dimensionality of the
accepted Hilbert space. -/
theorem finiteDimensional_iff_finite_hilbertBasis_index {ι : Type v}
    (b : HilbertBasis ι ℂ E) :
    FiniteDimensional ℂ E ↔ Finite ι := by
  constructor
  · intro h
    -- `b i` is an orthonormal family, hence linearly independent; in finite
    -- dimension a linearly independent family has finite index type.
    exact b.orthonormal.linearIndependent.finite
  · intro h
    -- A finite Hilbert basis is an orthonormal basis, i.e. a finite basis.
    letI : Fintype ι := Fintype.ofFinite ι
    exact b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite

/-- Forward direction, standalone form. -/
theorem finite_index_of_finiteDimensional_hilbertBasis {ι : Type v}
    (b : HilbertBasis ι ℂ E) [FiniteDimensional ℂ E] : Finite ι :=
  (finiteDimensional_iff_finite_hilbertBasis_index b).mp inferInstance

/-- Backward direction, standalone form. -/
theorem finiteDimensional_of_finite_hilbertBasis_index {ι : Type v}
    (b : HilbertBasis ι ℂ E) [Finite ι] : FiniteDimensional ℂ E :=
  (finiteDimensional_iff_finite_hilbertBasis_index b).mpr inferInstance

end NullConeGravity

#print axioms NullConeGravity.finiteDimensional_iff_finite_hilbertBasis_index
#print axioms NullConeGravity.finite_index_of_finiteDimensional_hilbertBasis
#print axioms NullConeGravity.finiteDimensional_of_finite_hilbertBasis_index
