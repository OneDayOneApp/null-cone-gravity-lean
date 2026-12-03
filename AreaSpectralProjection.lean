import AreaSpectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Area band projections from abstract spectral data

This file treats an abstract finitely additive projection-valued measure (PVM)
together with a self-adjoint area operator commuting with it, and derives the
properties of the resulting band projections: they are self-adjoint idempotents,
ranges belonging to disjoint bands are orthogonal, and a finite partition
decomposes the identity.

The resolution identity `area = ∫ λ dP(λ)` and the identification of `proj s`
with `1_s(area)` are NOT assumed.  The results below are conditional on the PVM
axioms; Mathlib does not yet provide the spectral theorem for self-adjoint
operators.  In particular the band subspaces are ranges of an abstract PVM, not
proved to be spectral subspaces of `area`.
-/

namespace NullConeGravity

open scoped InnerProductSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Abstract finitely additive projection-valued measure commuting with a
self-adjoint area operator.  `proj s` is a projection; the structure does not
assert that it is the spectral projection of `area`. -/
structure AreaSpectralMeasure (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  /-- An abstract spectral projection associated with the set `s`; it is not
  asserted to equal `1_s(area)`. -/
  proj : Set ℝ → E →L[ℂ] E
  proj_empty : proj ∅ = 0
  proj_univ : proj Set.univ = 1
  proj_inter : ∀ s t : Set ℝ, proj (s ∩ t) = proj s * proj t
  proj_compl : ∀ s : Set ℝ, proj s + proj sᶜ = 1
  proj_isSelfAdjoint : ∀ s : Set ℝ, IsSelfAdjoint (proj s)
  /-- The self-adjoint area operator commuting with the abstract PVM.  The
  structure does not assert that the PVM is the spectral measure of `area`. -/
  area : E →L[ℂ] E
  /-- The area operator is self-adjoint; no spectral resolution is assumed. -/
  area_isSelfAdjoint : IsSelfAdjoint area
  /-- The abstract projections commute with the area operator. -/
  area_commute : ∀ s : Set ℝ, area * proj s = proj s * area

namespace AreaSpectralMeasure

variable (μ : AreaSpectralMeasure E)

/-- Spectral projections are idempotent: restricting twice is restricting once. -/
theorem proj_idem (s : Set ℝ) : μ.proj s * μ.proj s = μ.proj s := by
  rw [← μ.proj_inter, Set.inter_self]

/-- The complement of a spectral projection is the complementary projection. -/
theorem proj_compl_eq (s : Set ℝ) : μ.proj sᶜ = 1 - μ.proj s := by
  have h := μ.proj_compl s
  rw [add_comm] at h
  exact eq_sub_of_add_eq h

/-- Spectral projections of disjoint sets annihilate each other. -/
theorem proj_mul_eq_zero_of_disjoint {s t : Set ℝ} (h : Disjoint s t) :
    μ.proj s * μ.proj t = 0 := by
  rw [← μ.proj_inter, Set.disjoint_iff_inter_eq_empty.mp h, μ.proj_empty]

/-- The spectral projection of a finite union of pairwise disjoint sets is
the sum of the individual projections. -/
theorem proj_union_of_disjoint {s t : Set ℝ} (h : Disjoint s t) :
    μ.proj (s ∪ t) = μ.proj s + μ.proj t := by
  have hc : (s ∪ t)ᶜ = sᶜ ∩ tᶜ := Set.compl_union s t
  have hsum : μ.proj (s ∪ t) + μ.proj (s ∪ t)ᶜ = 1 := μ.proj_compl (s ∪ t)
  rw [hc, μ.proj_inter, μ.proj_compl_eq s, μ.proj_compl_eq t] at hsum
  -- `hsum` now reads `P + (1 - P_s) * (1 - P_t) = 1`; the cross term vanishes.
  rw [sub_mul, one_mul, mul_sub, mul_one, μ.proj_mul_eq_zero_of_disjoint h, sub_zero] at hsum
  rw [eq_sub_of_add_eq hsum]
  abel

/-- Additivity over an arbitrary finite disjoint family of area bands. -/
theorem proj_biUnion_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (band : ι → Set ℝ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (band i) (band j)) :
    μ.proj (⋃ i ∈ s, band i) = ∑ i ∈ s, μ.proj (band i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.proj_empty]
  | insert a s ha ih =>
    have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (band i) (band j) :=
      fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    have hdisj_a : Disjoint (band a) (⋃ i ∈ s, band i) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx'
      have hai : a ≠ i := by rintro rfl; exact ha hi
      exact (Set.disjoint_left.mp
        (hdisj a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hai)) hx hxi
    rw [Finset.set_biUnion_insert, μ.proj_union_of_disjoint hdisj_a, ih hdisj',
      Finset.sum_insert ha]

/-- A finite partition of the area spectrum decomposes the identity into
orthogonal band projections. This is the completeness property used to build
the band-labelled Hilbert basis. -/
theorem sum_proj_eq_one {n : ℕ} (band : Fin n → Set ℝ)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (band i) (band j))
    (hcover : (⋃ i, band i) = Set.univ) :
    ∑ i : Fin n, μ.proj (band i) = 1 := by
  have h := μ.proj_biUnion_finset (Finset.univ : Finset (Fin n)) band (by
    intro i _ j _ hij
    exact hdisj i j hij)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin n)), band i) = Set.univ := by
    simpa using hcover
  rw [← h, hunion, μ.proj_univ]

/-- The band subspace is the range of the corresponding spectral projection. -/
def bandSubspace (s : Set ℝ) : Submodule ℂ E :=
  (μ.proj s).range

/-- The area operator preserves each band subspace. -/
theorem area_mem_bandSubspace {s : Set ℝ} {x : E} (hx : x ∈ μ.bandSubspace s) :
    μ.area x ∈ μ.bandSubspace s := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨μ.area y, ?_⟩
  have h := congrArg (fun f : E →L[ℂ] E => f y) (μ.area_commute s)
  simpa [mul_apply_eq_comp] using h.symm

/-- Every vector lies in its own band subspace after projection. -/
theorem proj_mem_bandSubspace (s : Set ℝ) (x : E) :
    μ.proj s x ∈ μ.bandSubspace s :=
  show μ.proj s x ∈ (μ.proj s).range from ⟨x, rfl⟩

/-- Band subspaces of disjoint bands are orthogonal. -/
theorem inner_eq_zero_of_disjoint_bands {s t : Set ℝ} (h : Disjoint s t)
    {x y : E} (hx : x ∈ μ.bandSubspace s) (hy : y ∈ μ.bandSubspace t) :
    ⟪x, y⟫_ℂ = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  calc
    ⟪(μ.proj s) a, (μ.proj t) b⟫_ℂ
        = ⟪a, (μ.proj s) ((μ.proj t) b)⟫_ℂ :=
          (μ.proj_isSelfAdjoint s).isSymmetric a ((μ.proj t) b)
    _ = ⟪a, ((μ.proj s) * (μ.proj t)) b⟫_ℂ := rfl
    _ = ⟪a, (0 : E →L[ℂ] E) b⟫_ℂ := by rw [μ.proj_mul_eq_zero_of_disjoint h]
    _ = 0 := by simp

/-- The band subspaces of a finite partition span a dense subspace, so they
meet the hypothesis of `exists_hilbertBasis_of_orthogonal_bands`. -/
theorem iSup_bandSubspace_topologicalClosure_eq_top {n : ℕ} (band : Fin n → Set ℝ)
    (hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (band i) (band j))
    (hcover : (⋃ i, band i) = Set.univ) :
    (⨆ i, μ.bandSubspace (band i)).topologicalClosure = ⊤ := by
  have hsum : ∑ i : Fin n, μ.proj (band i) = 1 := μ.sum_proj_eq_one band hdisj hcover
  have hle : ⊤ ≤ ⨆ i, μ.bandSubspace (band i) := by
    intro x _
    have hx : x = ∑ i : Fin n, μ.proj (band i) x := by
      have h := congrFun (congrArg (fun f : E →L[ℂ] E => (f : E → E)) hsum) x
      simpa [Finset.sum_apply] using h.symm
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      le_iSup (fun i => μ.bandSubspace (band i)) i
        (μ.proj_mem_bandSubspace (band i) x)
  rw [eq_top_iff]
  exact hle.trans (Submodule.le_topologicalClosure _)

/-- The restriction of the area operator to a band subspace, using the
invariance proved by `area_mem_bandSubspace`. -/
def areaOnBand (s : Set ℝ) : Module.End ℂ (μ.bandSubspace s) :=
  LinearMap.codRestrict _
    ((μ.area : E →ₗ[ℂ] E).comp (μ.bandSubspace s).subtype)
    fun x => μ.area_mem_bandSubspace x.2

/-- For the restriction of the area operator to a band subspace, the generic
charpoly counting bound applies.  This is not a claim that the band subspace is
a spectral subspace of `area`, nor that the spectrum lies in the band `s`. -/
theorem finite_area_spectrum_on_band (s : Set ℝ)
    [FiniteDimensional ℂ (μ.bandSubspace s)] :
    ∃ values : Finset ℂ, (↑values : Set ℂ) = spectrum ℂ (μ.areaOnBand s) ∧
      values.card ≤ Module.finrank ℂ (μ.bandSubspace s) ∧
      ∀ a, Module.finrank ℂ ((μ.areaOnBand s).eigenspace a) ≤
        Module.finrank ℂ (μ.bandSubspace s) :=
  finite_area_spectrum_bounds (μ.areaOnBand s)

end AreaSpectralMeasure

end NullConeGravity

#print axioms NullConeGravity.AreaSpectralMeasure.proj_idem
#print axioms NullConeGravity.AreaSpectralMeasure.sum_proj_eq_one
#print axioms NullConeGravity.AreaSpectralMeasure.inner_eq_zero_of_disjoint_bands
#print axioms NullConeGravity.AreaSpectralMeasure.iSup_bandSubspace_topologicalClosure_eq_top
#print axioms NullConeGravity.AreaSpectralMeasure.area_mem_bandSubspace
#print axioms NullConeGravity.AreaSpectralMeasure.finite_area_spectrum_on_band
