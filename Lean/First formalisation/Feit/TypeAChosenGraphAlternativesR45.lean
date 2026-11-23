import Feit.TypeALinearOriginalGraphScalarR44
import Feit.TypeAUnitaryOriginalGraphScalarR44
import Feit.ActualScalarStaircaseResidualR6

/-! The residual standard-Type-A argument for exactly the fixed-torus scalar
chosen by the original mixed caller. This applies the retained classification
to that same choice; it neither compares unrelated choices nor rebuilds the
scalar-orbit classification. The non-one-orbit branch gives the caller's
literal moved-orbit hypothesis or the original unequal-staircase profile. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace Feit.TypeAChosenGraphAlternativesR45.Linear
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 FiniteTorusCharacterFourierR3
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6


variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (GeneralLinearGroup (Fin n) F)) (hrho : rho = U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)


theorem original_residual_alternatives
    [Algebra (ZMod p) F]
    (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
    [IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
    (hn3 : 3 ≤ n) (f : ℕ) (hq : Nat.card F = p ^ f)
    (hgraphE : StandardLinearStabilizerImageR7.projection F (Fin n)
      (StandardLinearAutomorphismsR3.graph F (Fin n)) ∈
        StandardLinearStabilizerImageR7.image F (Fin n) chi)
    (hstairs : ∀ o, ∃ a, alpha.val o = StaircaseYoungDiagramsR2.staircase a)
    (hnot : ¬ ∃ c : Lˣ, c ∈ WeightedScalarStabilizerR6.support
        (weight L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
      ∀ x ∈ WeightedScalarStabilizerR6.support (weight L (scalarFrobenius F L) (commonLevel n) n alpha),
        c⁻¹ * x ∈ WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) :
    let scalarData := TypeALinearOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE
    let selectedScalar := Classical.choose scalarData
    (∃ u : Lˣ, weight L (scalarFrobenius F L) (commonLevel n) n alpha u ≠ 0 ∧
      u⁻¹ * (selectedScalar.val * u⁻¹) ∉
        WeightedScalarStabilizerR6.stabilizer (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) ∨
    (∃ c : Lˣ, ∃ a b : ℕ, 0 < b ∧ b < a ∧
      ScalarLabelPointExtensionR6.pointLabel L (scalarFrobenius F L) (commonLevel n) n alpha =
        FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (WeightedScalarStabilizerR6.stabilizer
            (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c a b ∧
      OrdinaryUniformRootCosetR6.Stable (scalarFrobenius F L)
        (Nat.card (WeightedScalarStabilizerR6.stabilizer
          (weight L (scalarFrobenius F L) (commonLevel n) n alpha))) c ∧
      n = Nat.card (WeightedScalarStabilizerR6.stabilizer
        (weight L (scalarFrobenius F L) (commonLevel n) n alpha)) * (a * (a + 1) / 2 + b * (b + 1) / 2)) := by
  classical
  dsimp only
  have hcases := ActualScalarStaircaseResidualR6.residual_alternatives
    L (scalarFrobenius F L) (commonLevel n) n alpha hn hstairs
    (Classical.choose (TypeALinearOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE)).val (Classical.choose_spec (TypeALinearOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE))
  rcases hcases with hUniform | hMoved | hUnequal
  · obtain ⟨c, hc, horbit, _⟩ := hUniform
    exact False.elim (hnot ⟨c, hc, horbit⟩)
  · obtain ⟨u, hu, hmoved, _⟩ := hMoved
    exact Or.inl ⟨u, hu, hmoved⟩
  · obtain ⟨_, _, _, _, _, _, c, a, b, hb, hba, hprofile, hstable, hrank⟩ := hUnequal
    exact Or.inr ⟨c, a, b, hb, hba, hprofile, hstable, hrank⟩

end Feit.TypeAChosenGraphAlternativesR45.Linear

namespace Feit.TypeAChosenGraphAlternativesR45.Unitary
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 FiniteTorusCharacterFourierR3
open FiniteUnitaryEigenKernelProfilesR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3


variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
local instance finiteSU : Finite (standardSU F K hquad n) := by
  letI : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
variable (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)


theorem original_residual_alternatives
    [Algebra (ZMod p) K]
    (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
    [Group.IsPerfect (standardSU F K hquad n)]
    [IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
    (hn3 : 3 ≤ n) (f : ℕ) (hq : Nat.card F = p ^ f)
    (hgraphE : SourceUnitaryActionOuterR7.projection F K hquad n
      (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) ∈
        StandardUnitaryStabilizerImageR7.image F K hquad n chi)
    (hstairs : ∀ o, ∃ a, alpha.val o = StaircaseYoungDiagramsR2.staircase a)
    (hnot : ¬ ∃ c : Lˣ, c ∈ WeightedScalarStabilizerR6.support
        (weight L (inverseFrobenius F L) (commonLevel n) n alpha) ∧
      ∀ x ∈ WeightedScalarStabilizerR6.support (weight L (inverseFrobenius F L) (commonLevel n) n alpha),
        c⁻¹ * x ∈ WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) :
    let scalarData := TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE
    let selectedScalar := Classical.choose scalarData
    (∃ u : Lˣ, weight L (inverseFrobenius F L) (commonLevel n) n alpha u ≠ 0 ∧
      u⁻¹ * (selectedScalar.val * u⁻¹) ∉
        WeightedScalarStabilizerR6.stabilizer (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) ∨
    (∃ c : Lˣ, ∃ a b : ℕ, 0 < b ∧ b < a ∧
      ScalarLabelPointExtensionR6.pointLabel L (inverseFrobenius F L) (commonLevel n) n alpha =
        FiniteSourceTwoColourTorusR6.scalarColour
          (Nat.card (WeightedScalarStabilizerR6.stabilizer
            (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c a b ∧
      OrdinaryUniformRootCosetR6.Stable (inverseFrobenius F L)
        (Nat.card (WeightedScalarStabilizerR6.stabilizer
          (weight L (inverseFrobenius F L) (commonLevel n) n alpha))) c ∧
      n = Nat.card (WeightedScalarStabilizerR6.stabilizer
        (weight L (inverseFrobenius F L) (commonLevel n) n alpha)) * (a * (a + 1) / 2 + b * (b + 1) / 2)) := by
  classical
  dsimp only
  have hcases := ActualScalarStaircaseResidualR6.residual_alternatives
    L (inverseFrobenius F L) (commonLevel n) n alpha hn hstairs
    (Classical.choose (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE)).val (Classical.choose_spec (TypeAUnitaryOriginalGraphScalarR44.exists_from_original_outer
      h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL hn3 f hq hgraphE))
  rcases hcases with hUniform | hMoved | hUnequal
  · obtain ⟨c, hc, horbit, _⟩ := hUniform
    exact False.elim (hnot ⟨c, hc, horbit⟩)
  · obtain ⟨u, hu, hmoved, _⟩ := hMoved
    exact Or.inl ⟨u, hu, hmoved⟩
  · obtain ⟨_, _, _, _, _, _, c, a, b, hb, hba, hprofile, hstable, hrank⟩ := hUnequal
    exact Or.inr ⟨c, a, b, hb, hba, hprofile, hstable, hrank⟩

end Feit.TypeAChosenGraphAlternativesR45.Unitary
