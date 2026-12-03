import Mathlib.Analysis.InnerProductSpace.l2Space

open scoped InnerProductSpace

namespace NullConeGravity

/-- Hilbert bases of orthogonal bands with dense total span combine into a
Hilbert basis whose labels retain their band index. -/
theorem exists_hilbertBasis_of_orthogonal_bands
    {𝕜 E κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {ι : κ → Type*} (band : κ → Submodule 𝕜 E)
    (b : ∀ k, HilbertBasis (ι k) 𝕜 (band k))
    (hortho : ∀ k l, k ≠ l → ∀ x : band k, ∀ y : band l, ⟪(x : E), (y : E)⟫_𝕜 = 0)
    (hdense : (⨆ k, band k).topologicalClosure = ⊤) :
    ∃ global : HilbertBasis (Σ k, ι k) 𝕜 E, ∀ k j, global ⟨k, j⟩ = (b k j : E) := by
  classical
  let v : (Σ k, ι k) → E := fun j => (b j.1 j.2 : E)
  have hv : Orthonormal 𝕜 v := by
    constructor
    · intro j
      exact (b j.1).orthonormal.norm_eq_one j.2
    · rintro ⟨k, i⟩ ⟨l, j⟩ hij
      by_cases h : k = l
      · subst l
        exact (b k).orthonormal.inner_eq_zero (fun h => hij (congrArg (Sigma.mk k) h))
      · exact hortho k l h (b k i) (b l j)
  let S := Submodule.span 𝕜 (Set.range v)
  have hband (k : κ) : band k ≤ S.topologicalClosure := by
    let U := Submodule.span 𝕜 (Set.range (b k))
    have hU : U.map (band k).subtype ≤ S := by
      unfold U
      rw [Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨k, j⟩, rfl⟩
    have h := (U.topologicalClosure_map (band k).subtypeL).trans
      (Submodule.topologicalClosure_mono hU)
    rw [show U.topologicalClosure = ⊤ from (b k).dense_span] at h
    intro x hx
    exact h ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  have hS : ⊤ ≤ S.topologicalClosure := by
    rw [← hdense]
    exact (⨆ k, band k).topologicalClosure_minimal (iSup_le hband) S.isClosed_topologicalClosure
  exact ⟨HilbertBasis.mk hv hS, fun k j => congrFun (HilbertBasis.coe_mk hv hS) ⟨k, j⟩⟩

end NullConeGravity

#print axioms NullConeGravity.exists_hilbertBasis_of_orthogonal_bands
