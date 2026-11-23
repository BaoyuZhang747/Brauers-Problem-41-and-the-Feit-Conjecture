import Feit.FiniteDualGreenDomainR6
import Feit.FullGreenFormulaCharactersR4
import Feit.OrdinaryCharacterAction

/-! Actual canonical GL irreducible characters under automorphisms of the
matrix group. Formula covariance is proved from the matrix primary indices
and the finite Fourier sum, then transferred through the old existence-only
Green realization input. No character covariance or label comparison is an
input. -/

noncomputable section
namespace Feit.FullGreenCharacterDomainR6
open FullGreenFormulaCharactersR4 FullGreenCharacterFormulaInputR4
open FiniteTorusDualLabelsR3 FiniteDualGreenDomainR6 MatrixPrimaryDomainR6
open NilpotentJordanBasisInputR3 MatrixGraphFrobeniusR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem linearLabels_cast {n m : ℕ} (hnm : n = m) (a : MulAut Lˣ)
    (hc : Commute (FiniteMatrixPrimaryOrbitsR3.scalarFrobenius F L) a)
    (lam : LinearLabels F L n) :
    cast (congrArg (LinearLabels F L) hnm) (linearLabels F L a hc n lam) =
      linearLabels F L a hc m (cast (congrArg (LinearLabels F L) hnm) lam) := by
  subst m
  rfl

theorem linearValueN_coefficients (n : ℕ) (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (lam : LinearLabels F L n) (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
      (linearLabels F L (Units.mapEquiv σ.toMulEquiv) (units_commute_frobenius F L σ) n lam)
      (coefficients τ g) = FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g := by
  unfold FiniteDualGreenMatrixValuesR4.linearValueN
  rw [linearLabels_cast F L (Fintype.card_fin n).symm]
  exact linearValue_coefficients h hb F L hJordan τ σ hs _ g

theorem linearValueN_inverseTranspose (n : ℕ) (lam : LinearLabels F L n)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) :
    FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) n lam)
      (inverseTranspose g) = FiniteDualGreenMatrixValuesR4.linearValueN h hb F L hJordan n lam g := by
  unfold FiniteDualGreenMatrixValuesR4.linearValueN
  rw [linearLabels_cast F L (Fintype.card_fin n).symm]
  exact linearValue_inverseTranspose h hb F L hJordan _ g

variable (hGL : LinearCharacterFormulaInput h hb hJordan) (n : ℕ) (hn : 0 < n)

theorem linearCharacter_coefficients (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (lam : LinearLabels F L n) :
    linearCharacter h hb hJordan hGL F L n hn
      (linearLabels F L (Units.mapEquiv σ.toMulEquiv) (units_commute_frobenius F L σ) n lam) =
      Irr.automorphism (coefficients τ) (linearCharacter h hb hJordan hGL F L n hn lam) := by
  apply Irr.ext
  intro g
  rw [Irr.automorphism_apply, linearCharacter_apply, linearCharacter_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    linearValueN_coefficients h hb hJordan F L n τ σ hs lam ((coefficients τ).symm g)

theorem linearCharacter_inverseTranspose (lam : LinearLabels F L n) :
    linearCharacter h hb hJordan hGL F L n hn
      (linearLabels F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) n lam) =
      Irr.automorphism inverseTranspose (linearCharacter h hb hJordan hGL F L n hn lam) := by
  apply Irr.ext
  intro g
  rw [Irr.automorphism_apply, linearCharacter_apply, linearCharacter_apply]
  simpa only [MulEquiv.apply_symm_apply] using
    linearValueN_inverseTranspose h hb hJordan F L n lam (inverseTranspose.symm g)

end Feit.FullGreenCharacterDomainR6
