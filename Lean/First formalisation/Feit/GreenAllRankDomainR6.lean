import Feit.GreenAllRankCharactersR6
import Feit.FullGreenCharacterDomainR6
import Feit.FullGreenUnitaryDomainR6

/-! Actual full canonical character covariance under matrix coefficient
and graph automorphisms at every rank. Positive ranks reuse the proved
formula results. At rank zero the actual group has its unique irreducible
character. No domain-covariance or rank-positivity premise is introduced. -/

noncomputable section
namespace Feit.GreenAllRankDomainR6
open GreenAllRankCharactersR6 FiniteTorusDualLabelsR3
open FullGreenCharacterFormulaInputR4 FiniteDualGreenDomainR6 MatrixPrimaryDomainR6
open MatrixGraphFrobeniusR3 CenteredStandardUnitaryGroupR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})

section Linear
variable (hGL : LinearCharacterFormulaInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem linearFull_coefficients (n : ℕ) (tau : F ≃+* F) (sigma : L ≃+* L)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) (lam : LinearLabels F L n) :
    linearFull h hb hJordan hGL F L n
      (linearLabels F L (Units.mapEquiv sigma.toMulEquiv) (units_commute_frobenius F L sigma) n lam) =
      Irr.automorphism (coefficients tau) (linearFull h hb hJordan hGL F L n lam) := by
  by_cases hn : 0<n
  · simp only [linearFull_pos h hb hJordan hGL F L n hn]
    exact FullGreenCharacterDomainR6.linearCharacter_coefficients h hb hJordan F L hGL n hn tau sigma hs lam
  · have hz : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.linearCharacter_unique F _).trans
      (RankZeroCharacterFactorsR6.linearCharacter_unique F _).symm

theorem linearFull_inverseTranspose (n : ℕ) (lam : LinearLabels F L n) :
    linearFull h hb hJordan hGL F L n
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) n lam) =
      Irr.automorphism inverseTranspose (linearFull h hb hJordan hGL F L n lam) := by
  by_cases hn : 0<n
  · simp only [linearFull_pos h hb hJordan hGL F L n hn]
    exact FullGreenCharacterDomainR6.linearCharacter_inverseTranspose h hb hJordan F L hGL n hn lam
  · have hz : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.linearCharacter_unique F _).trans
      (RankZeroCharacterFactorsR6.linearCharacter_unique F _).symm
end Linear

section Unitary
open FullGreenUnitaryDomainR6 StandardGeneralUnitaryAutomorphismsR3
variable (hGU : UnitaryCharacterFormulaInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)

theorem unitaryFull_coefficients (n : ℕ) (tau : K ≃+* K) (sigma : L ≃+* L)
    (hs : ∀x,sigma (e x)=e (tau x)) (lam : UnitaryLabels F L n) :
    unitaryFull h hb hJordan hGU F K L hquad e n
      (unitaryLabels F L (Units.mapEquiv sigma.toMulEquiv) (units_commute_inverseFrobenius F L sigma) n lam) =
      Irr.automorphism (coefficientAutomorphism F K hquad n tau)
        (unitaryFull h hb hJordan hGU F K L hquad e n lam) := by
  by_cases hn : 0<n
  · simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
    exact unitaryCharacter_coefficients F K L hquad e hJordan h hb hGU n hn tau sigma hs lam
  · have hz : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).trans
      (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).symm

theorem unitaryFull_graph (n : ℕ) (lam : UnitaryLabels F L n) :
    unitaryFull h hb hJordan hGU F K L hquad e n
      (unitaryLabels F L (MulEquiv.inv Lˣ) (inverse_commute_inverseFrobenius F L) n lam) =
      Irr.automorphism (graph F K hquad n) (unitaryFull h hb hJordan hGU F K L hquad e n lam) := by
  by_cases hn : 0<n
  · simp only [unitaryFull_pos h hb hJordan hGU F K L hquad e n hn]
    exact unitaryCharacter_graph F K L hquad e hJordan h hb hGU n hn lam
  · have hz : n=0 := Nat.eq_zero_of_not_pos hn
    subst n
    exact (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).trans
      (RankZeroCharacterFactorsR6.unitaryCharacter_unique F K hquad _).symm
end Unitary
end Feit.GreenAllRankDomainR6
