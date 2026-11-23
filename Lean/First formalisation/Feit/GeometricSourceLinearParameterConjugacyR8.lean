import Feit.GeometricSourceProfileConjugacyR8
import Feit.GeometricSourceLinearTorusPointsR8
import Feit.SourceLinearSpectralConjugacyR8

/-! The actual profile dual matrix is rationally conjugate to the SAME
chosen original source point. Profile multiplicity, geometric conjugacy and
target fixedness are all derived; only the registered actual Lang inputs remain. -/
noncomputable section
open scoped Classical
namespace Feit.GeometricSourceLinearParameterConjugacyR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteTorusDualLabelsR3
open GeometricSourceTorusTermsR6 ScalarLabelProjectiveCentralizerR6
open MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 FiniteFrobeniusFixedFieldR6 ActualSourceScalarLabelsR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (n : ℕ) (hn : 0<n)
  (alpha : ScalarLabels L (scalarFrobenius F L) (commonLevel n) n)
  (gamma : Profile (scalarFrobenius F L) (commonLevel n) n
    (labelsEquiv F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha))
  (hLang : LinearStatement F L)

theorem original_profile_conjugacy
    (hCycles : ∀r:ℕ,∀hr:0<r,
      letI : Finite (field F L r) := finite F L r hr
      letI : Algebra.IsAlgebraic (field F L r) L :=
        Algebra.IsAlgebraic.tower_top (K:=F) (field F L r)
      LinearStatement (field F L r) L) :
    ∃u : GeneralLinearGroup (Fin n) F,
      unitEmbedding (algebraMap F L)
        (u * SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang * u⁻¹) =
      GeometricSourceLinearTorusPointsR8.dualMatrix F L p ψ n
        (profileLabel (scalarFrobenius F L) (commonLevel n) n
          (labelsEquiv F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
            (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha) gamma) := by
  let mu := profileLabel (scalarFrobenius F L) (commonLevel n) n
    (labelsEquiv F L p ψ (scalarFrobenius F L) (Nat.card F : ℤ)
      (linear_power F L) (linear_cast_zero F L) (commonLevel n) (commonLevel_pos n) n alpha) gamma
  obtain ⟨v,hv⟩ := GeometricSourceProfileConjugacyR8.exists_permutation_conjugacy F L p ψ
    (scalarFrobenius F L) (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    (FiniteDualOrbitPowersR3.linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    n alpha gamma (SourceLinearFixedReindexR6.indexEquiv F L (commonLevel n) n alpha)
  change permutationUnit L v * SourceLinearFixedReindexR6.reindexGL F L (commonLevel n) n alpha
    (matrix L (scalarFrobenius F L) (commonLevel n) n alpha) * (permutationUnit L v)⁻¹ =
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (GeometricSourceLinearTorusPointsR8.dualTuple F L p ψ n mu) at hv
  let k := GeometricSourceLinearTorusPairR7.dualConjugator F L n mu * permutationUnit L v
  have hk : k * SourceLinearFixedReindexR6.reindexGL F L (commonLevel n) n alpha
      (matrix L (scalarFrobenius F L) (commonLevel n) n alpha) * k⁻¹ =
        GeometricSourceLinearTorusPointsR8.dualMatrix F L p ψ n mu := by
    change (_ * permutationUnit L v) * _ * (_ * permutationUnit L v)⁻¹ = _
    rw [_root_.mul_inv_rev]
    change _ = GeometricSourceLinearTorusPairR7.dualConjugator F L n mu *
      ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin n)
        (GeometricSourceLinearTorusPointsR8.dualTuple F L p ψ n mu) *
      (GeometricSourceLinearTorusPairR7.dualConjugator F L n mu)⁻¹
    rw [← hv]
    group
  have hfix := GeometricSourceLinearTorusPointsR8.dualMatrix_fixed F L p ψ n hn mu
  change MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L)
    (GeometricSourceLinearTorusPointsR8.dualMatrix F L p ψ n mu) = _ at hfix
  obtain ⟨u,hu⟩ := SourceLinearSpectralConjugacyR8.exists_finite_conjugator F L
    (commonLevel n) n alpha hn hLang hCycles k (by rw [hk]; exact hfix)
  exact ⟨u,hu.trans hk⟩

end Feit.GeometricSourceLinearParameterConjugacyR8
