/- Conditional use of the exact old column formulas registered in
outputs/formalisation/resume8-profile-toral-column-input-registration.json
(SHA256 bda23fb02aab5fb3a8a0aba0df635a11d5ce6927bee39a436f9cba4e949363a6).
Only the fixed genuinely published source, SAME psi and registered normalization
are interpreted; no input inhabitant or arbitrary column model is constructed. -/

import Feit.SourceOriginalProfileSignedSpanR8
import Feit.ActualProfileToralColumnInterfaceR8
import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.CenteredStandardSpecialUnitaryR3

/-! Actual registered-column consumer.
Original published characters expanded in actual intrinsic toral columns.
Every profile retains the SAME source scalar label and constructed dual point. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceOriginalProfileToralExpansionR8
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3
open ClassicalBlockRationalDLInterfaceR7 ClassicalToralDualityEvaluationInterfaceR7

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

section Linear
open NormalizedLinearSourceCharacterInterfaceR6
variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan
    (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0 < n) (alpha : LinearScalarLabels F L n)
  (rho : Irr ((Matrix (Fin n) (Fin n) F)ˣ)) (hrho : rho = U.character n hn alpha)

variable (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.LinearColumnInput F L p psi V h hb hJordan)

include hE2 hrho hEval hColumn in
theorem linear_restriction :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n
        (linearLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) F,
        rho (Matrix.SpecialLinearGroup.toGL g) = ∑ gamma, c gamma *
          (V.toralColumn (GeometricSourceLinearTorusPairR7.datum F L n hn) false
            (GeometricSourceLinearTorusPairR7.torusPair F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
            (V.dualCharacter (GeometricSourceLinearTorusPairR7.datum F L n hn) false
              (GeometricSourceLinearTorusPairR7.torusPair F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
              (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)))
            (GeometricSourceStandardRationalR8.linearEquiv F L n hn g) : ℂ) := by
  obtain ⟨c,hc⟩ := SourceOriginalProfileSignedSpanR8.linear_restriction h hb hJordan F L p psi U hE2 n hn alpha rho hrho
  refine ⟨c, fun g => (hc g).trans ?_⟩
  apply Finset.sum_congr rfl
  intro gamma _
  congr 1
  have he := hColumn (inferInstance : IsAlgClosed L) (Fact.out : p.Prime)
    (inferInstance : CharP L p) n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma) g
  rw [GeometricSourceIntrinsicCharactersR8.Linear.originalCharacter_eq F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma) p psi V hEval] at he
  exact he.symm

include hE2 hrho hEval hColumn in
theorem linear_datum :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n
        (linearLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : rationalGroup F L (GeometricSourceLinearTorusPairR7.datum F L n hn) false,
        rho (Matrix.SpecialLinearGroup.toGL ((GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm g)) = ∑ gamma, c gamma *
          (V.toralColumn (GeometricSourceLinearTorusPairR7.datum F L n hn) false
            (GeometricSourceLinearTorusPairR7.torusPair F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
            (V.dualCharacter (GeometricSourceLinearTorusPairR7.datum F L n hn) false
              (GeometricSourceLinearTorusPairR7.torusPair F L n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))
              (GeometricSourceLinearTorusPointsR8.dualPoint F L p psi n hn (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))) g : ℂ) := by
  obtain ⟨c,hc⟩ := linear_restriction h hb hJordan F L p psi U hE2 n hn alpha rho hrho V hEval hColumn
  refine ⟨c, fun g => ?_⟩
  simpa only [MulEquiv.apply_symm_apply] using hc ((GeometricSourceStandardRationalR8.linearEquiv F L n hn).symm g)
end Linear

section Unitary
open NormalizedUnitarySourceCharacterInterfaceR6
variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi
    (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0 < n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho = U.character n hn alpha)

variable (V : PublishedSource F L p psi)
  (hEval : ToralDualityEvaluationInput F L p psi V)
  (hColumn : ActualProfileToralColumnInterfaceR8.UnitaryColumnInput F L p psi V h hb hJordan K hquad e hGrove)

include hE2 hrho hEval hColumn in
theorem unitary_restriction :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n
        (unitaryLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : standardSU F K hquad n,
        rho (toGU F K hquad n g) = ∑ gamma, c gamma *
          (V.toralColumn (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
            (GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
            (V.dualCharacter (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
              (GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
              (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)))
            (GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e g) : ℂ) := by
  obtain ⟨c,hc⟩ := SourceOriginalProfileSignedSpanR8.unitary_restriction h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho
  refine ⟨c, fun g => (hc g).trans ?_⟩
  apply Finset.sum_congr rfl
  intro gamma _
  congr 1
  have he := hColumn (inferInstance : IsAlgClosed L) (Fact.out : p.Prime)
    (inferInstance : CharP L p) n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma) g
  rw [GeometricSourceIntrinsicCharactersR8.Unitary.originalCharacter_eq F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma) p psi V hEval] at he
  exact he.symm

include hE2 hrho hEval hColumn in
theorem unitary_datum :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n
        (unitaryLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : rationalGroup F L (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false,
        rho (toGU F K hquad n ((GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e).symm g)) = ∑ gamma, c gamma *
          (V.toralColumn (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
            (GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
            (V.dualCharacter (GeometricSourceUnitaryTorusPairR8.datum F L n hn) false
              (GeometricSourceUnitaryTorusPairR8.torusPair F L K hquad e hGrove n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))
              (GeometricSourceUnitaryTorusPointsR8.dualPoint F K L hquad e hGrove p psi n hn (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))) g : ℂ) := by
  obtain ⟨c,hc⟩ := unitary_restriction h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho V hEval hColumn
  refine ⟨c, fun g => ?_⟩
  simpa only [MulEquiv.apply_symm_apply] using hc ((GeometricSourceStandardRationalR8.unitaryEquiv F L n hn K hquad e).symm g)
end Unitary
end Feit.SourceOriginalProfileToralExpansionR8
