import Feit.GeometricSourceProfileConjugacyR8
import Feit.GeometricSourceUnitaryTorusPointsR8
import Feit.SourceUnitarySpectralConjugacyR8

/-! Rational conjugacy of the actual GU profile dual matrix to the SAME
original source point, retaining the original quadratic embedding, psi,
Grove isometries and chosen Lang solution. No spectral comparison is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceUnitaryParameterConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteUnitaryEigenKernelProfilesR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 ScalarLabelProjectiveCentralizerR6
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6 ActualSourceScalarLabelsR5

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n)
  (alpha : ScalarLabels L (inverseFrobenius F L) (commonLevel n) n)
  (gamma : Profile (inverseFrobenius F L) (commonLevel n) n
    (labelsEquiv F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha))
  (hLang : UnitaryStatement F L)

theorem original_profile_conjugacy
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L)
    (hOddCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      UnitaryStatement (field F L r) L) :
    ∃u : CenteredStandardUnitaryGroupR3.standardGU F K hquad n,
      unitEmbedding e.toRingHom
        (u * SourceUnitaryLangDescentR6.sourcePoint F L (commonLevel n) n alpha hn hLang K hquad e * u⁻¹).val =
      GeometricSourceUnitaryTorusPointsR8.dualMatrix F K L hquad e hGrove p ψ n
        (profileLabel (inverseFrobenius F L) (commonLevel n) n
          (labelsEquiv F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
            (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha) gamma) := by
  let mu := profileLabel (inverseFrobenius F L) (commonLevel n) n
    (labelsEquiv F L p ψ (inverseFrobenius F L) (-(Nat.card F : ℤ))
      (unitary_power F L) (unitary_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha) gamma
  obtain ⟨v,hv⟩ := GeometricSourceProfileConjugacyR8.exists_permutation_conjugacy F L p ψ
    (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    (FiniteDualOrbitPowersR3.unitary_power_conditions F) (commonLevel n) (commonLevel_pos n)
    n alpha gamma (SourceUnitaryFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
  change permutationUnit L v * SourceUnitaryFixedReindexR6.reindexGL F L (commonLevel n) n alpha
    (matrix L (inverseFrobenius F L) (commonLevel n) n alpha) * (permutationUnit L v)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (GeometricSourceUnitaryTorusPointsR8.dualTuple F L p ψ n mu) at hv
  let k := GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu * permutationUnit L v
  have hk : k * SourceUnitaryFixedReindexR6.reindexGL F L (commonLevel n) n alpha
      (matrix L (inverseFrobenius F L) (commonLevel n) n alpha) * k⁻¹ =
        GeometricSourceUnitaryTorusPointsR8.dualMatrix F K L hquad e hGrove p ψ n mu := by
    change (_ * permutationUnit L v) * _ * (_ * permutationUnit L v)⁻¹ = _
    rw [_root_.mul_inv_rev]
    change _ = GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu *
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (GeometricSourceUnitaryTorusPointsR8.dualTuple F L p ψ n mu) *
      (GeometricSourceUnitaryTorusPairR8.dualConjugator F L K hquad e hGrove n mu)⁻¹
    rw [← hv]
    group
  have hfix := GeometricSourceUnitaryTorusPointsR8.dualMatrix_fixed F K L hquad e hGrove p ψ n hn mu
  change StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) true
    (GeometricSourceUnitaryTorusPointsR8.dualMatrix F K L hquad e hGrove p ψ n mu) = _ at hfix
  obtain ⟨u,hu⟩ := SourceUnitarySpectralConjugacyR8.exists_finite_conjugator F L
    (commonLevel n) n alpha hn hLang K hquad e hCycles hOddCycles k (by rw [hk]; exact hfix)
  exact ⟨u,hu.trans hk⟩

end Feit.GeometricSourceUnitaryParameterConjugacyR8
