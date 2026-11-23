import Feit.CenteredLinearEmbeddedPairR3
import Feit.StandardLinearFieldGeneratorsR3

/-! The actual standard-generated SL automorphism subgroup is inner times
the actual embedded U1/eta stabilizer for the descending unipotent
staircase. All three generator factorizations are derived. No assertion
that standard generators exhaust all automorphisms is assumed here. -/

noncomputable section
namespace Feit.SourceLinearGeneratedSupplementR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2
open CenteredLinearEmbeddedPairR3 StandardLinearAutomorphismsR3

variable (a : ℕ) (ha : 2 ≤ a) (K : Type) [Field K] [Finite K]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev Group := Matrix.SpecialLinearGroup (Index (uniformLengths 1 a)) K
abbrev actualPair := pair K (uniformLengths 1 a) p
abbrev standard := generated K (Index (uniformLengths 1 a)) p

include ha in
theorem conjugation_mem_inner_sup_pair
    (g : (Matrix (Index (uniformLengths 1 a)) (Index (uniformLengths 1 a)) K)ˣ) :
    LinearMatrixConjugationR3.specialLinear g ∈ innerAutomorphisms (Group a K) ⊔ actualPair a K p := by
  obtain ⟨n, s, _, hc⟩ := CenteredLinearPairStabilizerR3.exists_specialLinear_stabilizer_factor
    K (uniformLengths 1 a) (SourceLinearGraphCharactersR3.lengths_injective a)
    (SourceLinearGraphCharactersR3.lengths_positive a) (SourceLinearGraphCharactersR3.lastString a ha)
    (SourceLinearGraphCharactersR3.lastString_length a ha) g
  have he : LinearMatrixConjugationR3.specialLinear g =
      MulAut.conj n * LinearMatrixConjugationR3.specialLinear s.val := by
    apply MulEquiv.ext
    exact hc
  rw [he]
  exact Subgroup.mul_mem_sup ⟨n, rfl⟩ (stabilizer_mem_pair K (uniformLengths 1 a) p s)

include ha in
theorem graph_mem_inner_sup_pair : graph K (Index (uniformLengths 1 a)) ∈
    innerAutomorphisms (Group a K) ⊔ actualPair a K p := by
  let c := graphConjugator K (uniformLengths 1 a) (SourceLinearGraphCharactersR3.lengths_injective a)
    (SourceLinearGraphCharactersR3.lengths_positive a) (SourceLinearGraphCharactersR3.lastString a ha)
    (SourceLinearGraphCharactersR3.lastString_length a ha)
  let b := correctedGraph K (uniformLengths 1 a) (SourceLinearGraphCharactersR3.lengths_injective a)
    (SourceLinearGraphCharactersR3.lengths_positive a) (SourceLinearGraphCharactersR3.lastString a ha)
    (SourceLinearGraphCharactersR3.lastString_length a ha)
  have hb : b ∈ actualPair a K p := correctedGraph_mem_pair K (uniformLengths 1 a) p
    (SourceLinearGraphCharactersR3.lengths_injective a) (SourceLinearGraphCharactersR3.lengths_positive a)
    (SourceLinearGraphCharactersR3.lastString a ha) (SourceLinearGraphCharactersR3.lastString_length a ha)
  have he : graph K (Index (uniformLengths 1 a)) = MulAut.conj c⁻¹ * b := by
    change _ = MulAut.conj c⁻¹ * (MulAut.conj c * graph K (Index (uniformLengths 1 a)))
    rw [map_inv, inv_mul_cancel_left]
  rw [he]
  exact Subgroup.mul_mem_sup ⟨c⁻¹, rfl⟩ hb

include ha in
theorem standard_le_inner_sup_pair : standard a K p ≤
    innerAutomorphisms (Group a K) ⊔ actualPair a K p := by
  apply (Subgroup.closure_le _).2
  intro α hα
  rcases hα with ⟨g, rfl⟩ | ⟨σ, rfl⟩ | rfl
  · exact conjugation_mem_inner_sup_pair a ha K p g
  · exact Subgroup.mem_sup_right (coefficients_mem_pair K (uniformLengths 1 a) p σ)
  · exact graph_mem_inner_sup_pair a ha K p

include ha in
/-- Every element of the concrete generated subgroup has the required
literal inner/pair-stabilizer factorization. -/
theorem innerProduct : SelectorAutomorphismGeometryR2.InnerProduct
    (standard a K p) (actualPair a K p) :=
  EmbeddedPairAutomorphismsR3.innerProduct_of_le_sup _ _ _
    (standard_le_inner_sup_pair a ha K p)

include ha in
theorem exists_inner_pair_factor (α : standard a K p) :
    ∃ n : Group a K, ∃ β : actualPair a K p, α.val = MulAut.conj n * β.val :=
  innerProduct a ha K p α

include ha in
/-- The existing selector semidirect geometry receives a proved product
condition for the concrete generated subgroup. -/
theorem selector_normal_sup_lower :
    SelectorAutomorphismGeometryR2.normal (standard a K p) ⊔
      SelectorAutomorphismGeometryR2.lower (standard a K p) (actualPair a K p) = ⊤ :=
  SelectorAutomorphismGeometryR2.normal_sup_lower _ _
    (StandardLinearAutomorphismsR3.inner_le_generated K (Index (uniformLengths 1 a)) p)
    (innerProduct a ha K p)

end Feit.SourceLinearGeneratedSupplementR3
