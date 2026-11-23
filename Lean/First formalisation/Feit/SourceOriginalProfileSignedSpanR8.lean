import Feit.SourceOriginalProfileFourierSpanR8
import Feit.NormalizedLinearSourceCharacterInterfaceR6
import Feit.NormalizedUnitarySourceCharacterInterfaceR6
import Feit.CenteredStandardSpecialUnitaryR3

/-! Exact original published restrictions expanded in signed profile Fourier
values. The external cycle sign is absorbed into the derived coefficients.
No Deligne--Lusztig column formula or series membership is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceOriginalProfileSignedSpanR8
open GeometricSourceTorusTermsR6 ActualSourceScalarLabelsR5
open FiniteTorusDualLabelsR3
open FiniteScalarFrobeniusOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteMatrixPrimaryOrbitsR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

private theorem rescale (c v : ℂ) (k : ℕ) :
    c*v = (c*(-1:ℂ)^k)*((-1:ℂ)^k*v) := by
  have hs : (-1:ℂ)^k*(-1:ℂ)^k=1 := by
    rw [← mul_pow]
    norm_num
  calc
    c*v = c*(((-1:ℂ)^k*(-1:ℂ)^k)*v) := by rw [hs, one_mul]
    _ = _ := by ring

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
theorem linear_restriction :
    ∃ c : Profile (scalarFrobenius F L) (commonLevel n) n
        (linearLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : Matrix.SpecialLinearGroup (Fin n) F,
        rho (Matrix.SpecialLinearGroup.toGL g) = ∑ gamma, c gamma * ((-1:ℂ)^(n-Nat.card
            (GeometricSourceTorusTermsR6.Cycle (scalarFrobenius F L) (commonLevel n) n
              (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))) *
          GeometricSourceProfileFourierValuesR8.linearValueN h hb F L hJordan n
            (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma)
            (Matrix.SpecialLinearGroup.toGL g)) := by
  obtain ⟨c,hc⟩ := SourceOriginalProfileFourierSpanR8.linear_restriction h hb hJordan F L p psi U hE2 n hn alpha rho hrho
  refine ⟨fun gamma => c gamma * (-1:ℂ)^(n-Nat.card
    (GeometricSourceTorusTermsR6.Cycle (scalarFrobenius F L) (commonLevel n) n
      (profileLabel _ _ _ (linearLabelsEquiv F L p psi n alpha) gamma))), fun g => ?_⟩
  rw [hc g]
  apply Finset.sum_congr rfl
  intro gamma _
  exact rescale _ _ _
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
theorem unitary_restriction :
    ∃ c : Profile (inverseFrobenius F L) (commonLevel n) n
        (unitaryLabelsEquiv F L p psi n alpha) → ℂ,
      ∀ g : standardSU F K hquad n,
        rho (toGU F K hquad n g) = ∑ gamma, c gamma * ((-1:ℂ)^(n-Nat.card
            (GeometricSourceTorusTermsR6.Cycle (inverseFrobenius F L) (commonLevel n) n
              (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))) *
          GeometricSourceProfileFourierValuesR8.unitaryValue h hb F K L hquad e hJordan n
            (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma)
            (toGU F K hquad n g)) := by
  obtain ⟨c,hc⟩ := SourceOriginalProfileFourierSpanR8.unitary_restriction h hb hJordan F L K hquad e hGrove p psi U hE2 n hn alpha rho hrho
  refine ⟨fun gamma => c gamma * (-1:ℂ)^(n-Nat.card
    (GeometricSourceTorusTermsR6.Cycle (inverseFrobenius F L) (commonLevel n) n
      (profileLabel _ _ _ (unitaryLabelsEquiv F L p psi n alpha) gamma))), fun g => ?_⟩
  rw [hc g]
  apply Finset.sum_congr rfl
  intro gamma _
  exact rescale _ _ _
end Unitary
end Feit.SourceOriginalProfileSignedSpanR8
