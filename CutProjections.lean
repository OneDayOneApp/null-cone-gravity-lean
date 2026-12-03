import NullConeGravity
import Mathlib.Analysis.InnerProductSpace.l2Space

open Filter
open scoped Topology

namespace NullConeGravity

/-- A net of contractions that eventually fixes each point of a dense set
converges pointwise to the identity. -/
theorem tendsto_apply_of_eventually_fixed_dense
    {I E : Type*} [PseudoMetricSpace E] {l : Filter I}
    (P : I → E → E) (hP : ∀ i, LipschitzWith 1 (P i))
    {D : Set E} (hD : Dense D)
    (hfix : ∀ y ∈ D, ∀ᶠ i in l, P i y = y) (x : E) :
    Tendsto (fun i => P i x) l (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.mp hD x (ε / 2) (half_pos hε)
  have hyx : dist y x < ε / 2 := hy
  filter_upwards [hfix y hyD] with i hi
  have hc : dist (P i x) (P i y) ≤ dist x y := by
    simpa using (hP i).dist_le_mul x y
  rw [hi] at hc
  calc
    dist (P i x) x ≤ dist (P i x) y + dist y x := dist_triangle _ _ _
    _ ≤ dist x y + dist y x := add_le_add_left hc _
    _ < ε := by rw [dist_comm x y]; linarith

variable {ι 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Orthogonal projection onto the span of a finite set of Hilbert basis vectors. -/
noncomputable def finiteBasisProjection (b : HilbertBasis ι 𝕜 E) (s : Finset ι) : E →L[𝕜] E :=
  let U := Submodule.span 𝕜 (b '' (s : Set ι))
  letI : FiniteDimensional 𝕜 U := Module.Finite.span_of_finite 𝕜 (s.finite_toSet.image b)
  U.starProjection

/-- Finite basis projections are contractions. -/
theorem finiteBasisProjection_lipschitz
    (b : HilbertBasis ι 𝕜 E) (s : Finset ι) : LipschitzWith 1 (finiteBasisProjection b s) := by
  let _ := Module.Finite.span_of_finite 𝕜 (s.finite_toSet.image b)
  unfold finiteBasisProjection
  exact Submodule.lipschitzWith_starProjection _

/-- The orthogonal projections onto an increasing net of finite sets of basis
vectors converge strongly when each basis label is eventually included. -/
theorem finiteBasisProjection_tendsto
    {I : Type*} {l : Filter I} (b : HilbertBasis ι 𝕜 E) (cut : I → Finset ι)
    (hcovers : ∀ j, ∀ᶠ i in l, j ∈ cut i) (x : E) :
    Tendsto (fun i => finiteBasisProjection b (cut i) x) l (𝓝 x) := by
  classical
  have hd : Dense (Submodule.span 𝕜 (Set.range b) : Set E) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, b.dense_span]
    rfl
  apply tendsto_apply_of_eventually_fixed_dense _ _ hd _ x
  · intro i
    exact finiteBasisProjection_lipschitz b (cut i)
  · intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      filter_upwards [hcovers j] with i hi
      let _ := Module.Finite.span_of_finite 𝕜 ((cut i).finite_toSet.image b)
      unfold finiteBasisProjection
      exact Submodule.starProjection_eq_self_iff.mpr
        (Submodule.subset_span ⟨j, hi, rfl⟩)
    | zero => simp
    | add u v _ _ hu hv =>
      filter_upwards [hu, hv] with i hi hj
      simp [map_add, hi, hj]
    | smul a u _ hu =>
      filter_upwards [hu] with i hi
      simp [map_smul, hi]

/-- Finite unions of covering blocks give a strongly convergent net of
orthogonal projections, including for uncountable Hilbert bases. -/
theorem finiteBlockProjection_tendsto
    {κ : Type*} [DecidableEq ι] [DecidableEq κ] (b : HilbertBasis ι 𝕜 E)
    (block : κ → Finset ι) (covers : ∀ j, ∃ k, j ∈ block k) (x : E) :
    Tendsto (fun cut : Finset κ => finiteBasisProjection b (cut.biUnion block) x)
      atTop (𝓝 x) := by
  apply finiteBasisProjection_tendsto
  intro j
  filter_upwards [eventually_subset_of_finite_blocks block covers {j}] with cut hcut
  exact hcut (Finset.mem_singleton_self j)

/-- Each fiber of a product-indexed basis is one finite block. -/
noncomputable def productBasisBlock {κ : Type*} (r : ℕ) (e : ι ≃ κ × Fin r)
    (k : κ) : Finset ι :=
  Finset.univ.map ⟨fun j => e.symm (k, j), fun _ _ h => congrArg Prod.snd (e.symm.injective h)⟩

/-- In particular, partitions into finite cycles give strongly convergent
cycle-cut projections via their enumeration by a product. -/
theorem productBasisProjection_tendsto
    {κ : Type*} [DecidableEq ι] [DecidableEq κ] {r : ℕ}
    (e : ι ≃ κ × Fin r) (b : HilbertBasis ι 𝕜 E) (x : E) :
    Tendsto
      (fun cut : Finset κ => finiteBasisProjection b (cut.biUnion (productBasisBlock r e)) x)
      atTop (𝓝 x) := by
  apply finiteBlockProjection_tendsto
  intro j
  refine ⟨(e j).1, Finset.mem_map.mpr ⟨(e j).2, Finset.mem_univ _, ?_⟩⟩
  exact e.symm_apply_apply j

end NullConeGravity

#print axioms NullConeGravity.productBasisProjection_tendsto
