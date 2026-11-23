import Feit.GeometricSourceDirectProfileSpanR8
import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.CenteredStandardSpecialUnitaryR3

/-! Original published U/E2 characters are finite linear combinations of
actual raw Fourier profile values. The same coefficient family evaluates
the literal determinant-one restriction. Profiles retain the original
source label; no toral-column comparison or series premise is supplied. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceOriginalProfileFourierSpanR8
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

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

include hE2 hrho in
theorem linear_original :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n
        (linearLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : (Matrix (Fin n) (Fin n) F)ˣ,
        rho g = ∑ gamma, c gamma *
          GeometricSourceProfileFourierValuesR8.linearValueN h hb F L hJordan n
            (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma) g := by
  obtain ⟨c,hc⟩ := GeometricSourceDirectProfileSpanR8.linear_valuesN F L n h hb hJordan
    (linearLabelsEquiv F L p psi n alpha)
  refine ⟨c, fun g => ?_⟩
  rw [hrho]
  exact (hE2 n hn alpha g).trans (hc g).symm

include hE2 hrho in
theorem linear_restriction :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n
        (linearLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) F,
        rho (Matrix.SpecialLinearGroup.toGL g) = ∑ gamma, c gamma *
          GeometricSourceProfileFourierValuesR8.linearValueN h hb F L hJordan n
            (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)
            (Matrix.SpecialLinearGroup.toGL g) := by
  obtain ⟨c,hc⟩ := linear_original h hb hJordan F L p psi U hE2 n hn alpha rho hrho
  exact ⟨c, fun g => hc (Matrix.SpecialLinearGroup.toGL g)⟩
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

include hE2 hrho in
theorem unitary_original :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n
        (unitaryLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : standardGU F K hquad n,
        rho g = ∑ gamma, c gamma *
          GeometricSourceProfileFourierValuesR8.unitaryValue h hb F K L hquad e hJordan n
            (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma) g := by
  obtain ⟨c,hc⟩ := GeometricSourceDirectProfileSpanR8.unitary_values F L n h hb hJordan
    K hquad e (unitaryLabelsEquiv F L p psi n alpha)
  refine ⟨c, fun g => ?_⟩
  rw [hrho]
  exact (hE2 n hn alpha g).trans (hc g).symm

include hE2 hrho in
theorem unitary_restriction :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n
        (unitaryLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : standardSU F K hquad n,
        rho (toGU F K hquad n g) = ∑ gamma, c gamma *
          GeometricSourceProfileFourierValuesR8.unitaryValue h hb F K L hquad e hJordan n
            (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)
            (toGU F K hquad n g) := by
  obtain ⟨c,hc⟩ := unitary_original h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho
  exact ⟨c, fun g => hc (toGU F K hquad n g)⟩
end Unitary
end Feit.SourceOriginalProfileFourierSpanR8
