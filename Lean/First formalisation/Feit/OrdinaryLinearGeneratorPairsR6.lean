import Feit.OrdinaryLinearGraphPairR6
import Feit.OrdinaryLinearDatumInertiaR6

/-! Each literal standard SL generator lifts to an actual automorphism of
GL and is an actual GL conjugation times an automorphism preserving the
original centered U1/eta pair. Coefficients preserve the pair directly;
inverse transpose uses the unrestricted signed reversal, with no length-one
string and no supplied character or pair transport. -/

noncomputable section
namespace Feit.OrdinaryLinearGeneratorPairsR6
open CenteredJordanSumR2 CenteredLinearEmbeddedPairR3

variable (K : Type) [Field K] [Finite K]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

local notation "GL" => (Matrix (Index lengths) (Index lengths) K)ˣ
local notation "SL" => Matrix.SpecialLinearGroup (Index lengths) K
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)
local notation "c" => OrdinaryKernelSelectedPairInertiaR6.conjugationHom
  (Matrix.GeneralLinearGroup.det : GL →* Kˣ) j Matrix.SpecialLinearGroup.toGL_injective
  (GeneralLinearDeterminantQuotientR3.determinant_ker K (Index lengths))

theorem generators_lift_factor (alpha : MulAut SL)
    (halpha : alpha ∈ StandardLinearAutomorphismsR3.generators K (Index lengths) p) :
    ∃ E : MulAut GL, (∀ x : SL, E (j x) = j (alpha x)) ∧
      ∃ g : GL, ∃ b : pair K lengths p, alpha = c g * (b : MulAut SL) := by
  rcases halpha with ⟨g, rfl⟩ | ⟨sigma, rfl⟩ | rfl
  · refine ⟨MulAut.conj g, ?_, g, 1, ?_⟩
    · intro x
      exact (LinearMatrixConjugationR3.toGL_specialLinear g x).symm
    · simp only [Subgroup.coe_one, mul_one, OrdinaryLinearDatumInertiaR6.conjugation_eq]
  · refine ⟨MatrixGraphFrobeniusR3.coefficients sigma.toRingEquiv, ?_, 1,
      ⟨LinearCoefficientAutomorphismsR3.specialLinear sigma.toRingEquiv,
        coefficients_mem_pair K lengths p sigma⟩, ?_⟩
    · intro x
      apply Units.ext
      rfl
    · simp only [map_one, one_mul]
  · refine ⟨MatrixGraphFrobeniusR3.inverseTranspose, ?_,
      (CenteredGraphConjugacyR3.graphUnit lengths)⁻¹,
      ⟨OrdinaryLinearGraphPairR6.correctedGraph K lengths,
        OrdinaryLinearGraphPairR6.correctedGraph_mem_pair K lengths p⟩, ?_⟩
    · intro x
      exact (StandardLinearAutomorphismsR3.toGL_graph K (Index lengths) x).symm
    · change StandardLinearAutomorphismsR3.graph K (Index lengths) =
        c ((CenteredGraphConjugacyR3.graphUnit lengths)⁻¹) *
          OrdinaryLinearGraphPairR6.correctedGraph K lengths
      rw [map_inv, OrdinaryLinearDatumInertiaR6.conjugation_eq]
      simp only [OrdinaryLinearGraphPairR6.correctedGraph, inv_mul_cancel_left]

end Feit.OrdinaryLinearGeneratorPairsR6
