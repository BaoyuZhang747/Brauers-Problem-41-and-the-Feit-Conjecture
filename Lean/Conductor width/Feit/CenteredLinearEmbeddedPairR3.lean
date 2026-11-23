import Feit.EmbeddedPairAutomorphismsR3
import Feit.EmbeddedHeisenbergInductionR3
import Feit.StandardLinearAutomorphismsR3
import Feit.SourceLinearAutomorphismPairR3

/-! The original Heisenberg irreducible on its actual image in SL, with
literal coefficient, datum-stabilizer and corrected graph actions. All
pair-stabilizer membership is proved from the corresponding matrix action
and the already derived character invariance. -/

noncomputable section
namespace Feit.CenteredLinearEmbeddedPairR3
open CenteredJordanSumR2 CenteredUnipotentHeisenbergR2
open WeightedUnipotentSpecialLinearR2 EmbeddedPairAutomorphismsR3

variable (K : Type) [Field K] [Finite K] {S : Type} [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev inclusion : upper K lengths →* Matrix.SpecialLinearGroup (Index lengths) K :=
  toSpecialLinear (weights lengths) 1 zero_lt_one

omit [Finite K] in
theorem inclusion_injective : Function.Injective (inclusion K lengths) :=
  toSpecialLinear_injective (weights lengths) 1 zero_lt_one

omit [Finite K] in
theorem toGL_inclusion (u : upper K lengths) :
    Matrix.SpecialLinearGroup.toGL (inclusion K lengths u) = u.val := Units.ext rfl

abbrev embeddedUpper := (inclusion K lengths).range

abbrev upperEquiv : upper K lengths ≃* embeddedUpper K lengths :=
  EmbeddedHeisenbergInductionR3.upperEquiv (inclusion K lengths) (inclusion_injective K lengths)

def embeddedEta : Irr (embeddedUpper K lengths) :=
  EmbeddedHeisenbergInductionR3.imageEta (inclusion K lengths) (inclusion_injective K lengths)
    (normal K lengths) (theta K lengths p) (theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p)

theorem embeddedEta_original (u : upper K lengths) :
    embeddedEta K lengths p (upperEquiv K lengths u) = eta K lengths p u :=
  EmbeddedHeisenbergInductionR3.imageEta_original (inclusion K lengths) (inclusion_injective K lengths)
    (normal K lengths) (theta K lengths p) (theta_invariant K lengths p)
    (commutator_mem_normal K lengths) (theta_radical K lengths p) u

abbrev pair : Subgroup (MulAut (Matrix.SpecialLinearGroup (Index lengths) K)) :=
  pairStabilizer (embeddedUpper K lengths) (embeddedEta K lengths p)

theorem coefficients_mem_pair (σ : K ≃ₐ[ZMod p] K) :
    LinearCoefficientAutomorphismsR3.specialLinear σ.toRingEquiv ∈ pair K lengths p := by
  apply mem_of_equiv (embeddedUpper K lengths) (embeddedEta K lengths p)
    (upperEquiv K lengths) (eta K lengths p) (embeddedEta_original K lengths p)
    (LinearCoefficientAutomorphismsR3.specialLinear σ.toRingEquiv)
    (LinearCoefficientAutomorphismsR3.filtration σ.toRingEquiv (weights lengths) 1 zero_lt_one)
  · exact LinearCoefficientAutomorphismsR3.specialLinear_inclusion σ.toRingEquiv (weights lengths) 1 zero_lt_one
  · exact CenteredLinearCoefficientCharactersR3.eta_invariant p K lengths σ

theorem stabilizer_mem_pair (s : CenteredLinearPairStabilizerR3.stabilizer K lengths) :
    LinearMatrixConjugationR3.specialLinear s.val ∈ pair K lengths p := by
  apply mem_of_equiv (embeddedUpper K lengths) (embeddedEta K lengths p)
    (upperEquiv K lengths) (eta K lengths p) (embeddedEta_original K lengths p)
    (LinearMatrixConjugationR3.specialLinear s.val)
    (CenteredLinearPairStabilizerR3.filtrationAutomorphism K lengths s 1 zero_lt_one)
  · exact CenteredLinearPairStabilizerR3.specialLinear_inclusion K lengths s 1 zero_lt_one
  · exact CenteredLinearPairStabilizerR3.eta_invariant K lengths p s

variable (hl : Function.Injective lengths) (hp : ∀ s, 0 < lengths s)
    (s₀ : S) (h₀ : lengths s₀ = 1)

def graphConjugator : Matrix.SpecialLinearGroup (Index lengths) K :=
  ⟨(CenteredLinearGraphCharactersR3.conjugator K lengths hl hp s₀ h₀).val,
    CenteredLinearGraphCharactersR3.conjugator_det K lengths hl hp s₀ h₀⟩

omit [Finite K] in
theorem toGL_graphConjugator : Matrix.SpecialLinearGroup.toGL (graphConjugator K lengths hl hp s₀ h₀) =
    CenteredLinearGraphCharactersR3.conjugator K lengths hl hp s₀ h₀ := Units.ext rfl

def correctedGraph : MulAut (Matrix.SpecialLinearGroup (Index lengths) K) :=
  MulAut.conj (graphConjugator K lengths hl hp s₀ h₀) * StandardLinearAutomorphismsR3.graph K (Index lengths)

theorem correctedGraph_inclusion (u : upper K lengths) :
    inclusion K lengths
      (CenteredLinearGraphCharactersR3.filtrationAutomorphism K lengths hl hp s₀ h₀ 1 zero_lt_one u) =
    correctedGraph K lengths hl hp s₀ h₀ (inclusion K lengths u) := by
  apply Matrix.SpecialLinearGroup.toGL_injective
  change (inclusion K lengths
      (CenteredLinearGraphCharactersR3.filtrationAutomorphism K lengths hl hp s₀ h₀ 1 zero_lt_one u)).toGL =
    Matrix.SpecialLinearGroup.toGL
      (graphConjugator K lengths hl hp s₀ h₀ *
        StandardLinearAutomorphismsR3.graph K (Index lengths) (inclusion K lengths u) *
          (graphConjugator K lengths hl hp s₀ h₀)⁻¹)
  rw [map_mul, map_mul, map_inv, toGL_graphConjugator, StandardLinearAutomorphismsR3.toGL_graph]
  rw [toGL_inclusion, toGL_inclusion]
  exact CenteredLinearGraphCharactersR3.filtrationAutomorphism_val K lengths hl hp s₀ h₀ 1 zero_lt_one u

theorem correctedGraph_mem_pair : correctedGraph K lengths hl hp s₀ h₀ ∈ pair K lengths p := by
  apply mem_of_equiv (embeddedUpper K lengths) (embeddedEta K lengths p)
    (upperEquiv K lengths) (eta K lengths p) (embeddedEta_original K lengths p)
    (correctedGraph K lengths hl hp s₀ h₀)
    (CenteredLinearGraphCharactersR3.filtrationAutomorphism K lengths hl hp s₀ h₀ 1 zero_lt_one)
  · exact correctedGraph_inclusion K lengths hl hp s₀ h₀
  · exact CenteredLinearGraphCharactersR3.eta_invariant K lengths hl hp s₀ h₀ p

end Feit.CenteredLinearEmbeddedPairR3
