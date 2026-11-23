import Feit.SourceScalarDomainPointsR6
import Feit.FullGreenCharacterDomainR6
import Feit.FullGreenUnitaryDomainR6
import Feit.SourcePacketCriterionR6
import Feit.FiniteFieldAutomorphismExtensionR6

/-! The original same-psi scalar labels and canonical characters under
actual coefficient and graph automorphisms of GL and standard GU. The
coefficient embedding square is explicit here; its finite-field existence
is a separate theorem. No label action or character covariance is assumed. -/

noncomputable section
namespace Feit.SourceFullGreenDomainR6
open ActualSourceScalarLabelsR5 SourceScalarDomainLabelsR6
open FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3 MatrixPrimaryDomainR6
open FullGreenUnitaryDomainR6 SourcePacketCriterionR6
open FullGreenCharacterFormulaInputR4 NilpotentJordanBasisInputR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

def linearScalarDomain (a : MulAut Lˣ) (hc : Commute (scalarFrobenius F L) a)
    (n : ℕ) : LinearScalarLabels F L n → LinearScalarLabels F L n :=
  scalarLabelDomain (scalarFrobenius F L) a hc (commonLevel n) n

def unitaryScalarDomain (a : MulAut Lˣ) (hc : Commute (inverseFrobenius F L) a)
    (n : ℕ) : UnitaryScalarLabels F L n → UnitaryScalarLabels F L n :=
  scalarLabelDomain (inverseFrobenius F L) a hc (commonLevel n) n

variable (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)

theorem linearLabelsEquiv_domain (a : MulAut Lˣ)
    (hc : Commute (scalarFrobenius F L) a) (n : ℕ) (lam : LinearScalarLabels F L n) :
    linearLabelsEquiv F L p ψ n (linearScalarDomain F L a hc n lam) =
      FiniteDualGreenDomainR6.linearLabels F L a hc n (linearLabelsEquiv F L p ψ n lam) :=
  labelsEquiv_domain (scalarFrobenius F L) a hc (commonLevel n) F p ψ (Nat.card F)
    (linear_power F L) (linear_cast_zero F L) (commonLevel_pos n) n lam

theorem unitaryLabelsEquiv_domain (a : MulAut Lˣ)
    (hc : Commute (inverseFrobenius F L) a) (n : ℕ) (lam : UnitaryScalarLabels F L n) :
    unitaryLabelsEquiv F L p ψ n (unitaryScalarDomain F L a hc n lam) =
      FiniteDualGreenDomainR6.unitaryLabels F L a hc n (unitaryLabelsEquiv F L p ψ n lam) :=
  labelsEquiv_domain (inverseFrobenius F L) a hc (commonLevel n) F p ψ (-(Nat.card F : ℤ))
    (unitary_power F L) (unitary_cast_zero F L) (commonLevel_pos n) n lam

variable [IsAlgClosed L]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInput.{0,0})

theorem linearRho_coefficients (hGL : LinearCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (τ : F ≃+* F) (σ : L ≃+* L)
    (hs : ∀ x, σ (algebraMap F L x) = algebraMap F L (τ x))
    (lam : LinearScalarLabels F L n) :
    linearRho h hb hJordan hGL F L n hn p ψ
      (linearScalarDomain F L (Units.mapEquiv σ.toMulEquiv)
        (units_commute_frobenius F L σ) n lam) =
      Irr.automorphism (MatrixGraphFrobeniusR3.coefficients τ)
        (linearRho h hb hJordan hGL F L n hn p ψ lam) := by
  unfold linearRho
  rw [linearLabelsEquiv_domain]
  exact FullGreenCharacterDomainR6.linearCharacter_coefficients h hb hJordan F L hGL n hn τ σ hs _

theorem linearRho_graph (hGL : LinearCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (lam : LinearScalarLabels F L n) :
    linearRho h hb hJordan hGL F L n hn p ψ
      (linearScalarDomain F L (MulEquiv.inv Lˣ) (inverse_commute_frobenius F L) n lam) =
      Irr.automorphism MatrixGraphFrobeniusR3.inverseTranspose
        (linearRho h hb hJordan hGL F L n hn p ψ lam) := by
  unfold linearRho
  rw [linearLabelsEquiv_domain]
  exact FullGreenCharacterDomainR6.linearCharacter_inverseTranspose h hb hJordan F L hGL n hn _

theorem linearRho_coefficients_exists (hGL : LinearCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (τ : F ≃+* F) (lam : LinearScalarLabels F L n) :
    ∃ σ : L ≃+* L, (∀ x, σ (algebraMap F L x) = algebraMap F L (τ x)) ∧
      linearRho h hb hJordan hGL F L n hn p ψ
        (linearScalarDomain F L (Units.mapEquiv σ.toMulEquiv)
          (units_commute_frobenius F L σ) n lam) =
        Irr.automorphism (MatrixGraphFrobeniusR3.coefficients τ)
          (linearRho h hb hJordan hGL F L n hn p ψ lam) := by
  obtain ⟨σ,hs⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension F L (algebraMap F L) τ
  exact ⟨σ,hs,linearRho_coefficients F L p ψ h hb hJordan hGL n hn τ σ hs lam⟩

variable (K : Type) [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)

theorem unitaryRho_coefficients (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (τ : K ≃+* K) (σ : L ≃+* L)
    (hs : ∀ x, σ (e x) = e (τ x)) (lam : UnitaryScalarLabels F L n) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
      (unitaryScalarDomain F L (Units.mapEquiv σ.toMulEquiv)
        (units_commute_inverseFrobenius F L σ) n lam) =
      Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n τ)
        (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam) := by
  unfold unitaryRho
  rw [unitaryLabelsEquiv_domain]
  exact FullGreenUnitaryDomainR6.unitaryCharacter_coefficients F K L hquad e hJordan h hb hGU n hn τ σ hs _

theorem unitaryRho_graph (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (lam : UnitaryScalarLabels F L n) :
    unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
      (unitaryScalarDomain F L (MulEquiv.inv Lˣ) (inverse_commute_inverseFrobenius F L) n lam) =
      Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.graph F K hquad n)
        (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam) := by
  unfold unitaryRho
  rw [unitaryLabelsEquiv_domain]
  exact FullGreenUnitaryDomainR6.unitaryCharacter_graph F K L hquad e hJordan h hb hGU n hn _

theorem unitaryRho_coefficients_exists (hGU : UnitaryCharacterFormulaInput h hb hJordan)
    (n : ℕ) (hn : 0 < n) (τ : K ≃+* K) (lam : UnitaryScalarLabels F L n) :
    ∃ σ : L ≃+* L, (∀ x, σ (e x) = e (τ x)) ∧
      unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ
        (unitaryScalarDomain F L (Units.mapEquiv σ.toMulEquiv)
          (units_commute_inverseFrobenius F L σ) n lam) =
        Irr.automorphism (StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad n τ)
          (unitaryRho h hb hJordan hGU F K L hquad e n hn p ψ lam) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  obtain ⟨σ,hs⟩ := FiniteFieldAutomorphismExtensionR6.exists_extension K L e.toRingHom τ
  exact ⟨σ,hs,unitaryRho_coefficients F L p ψ h hb hJordan K hquad e hGU n hn τ σ hs lam⟩

end Feit.SourceFullGreenDomainR6
