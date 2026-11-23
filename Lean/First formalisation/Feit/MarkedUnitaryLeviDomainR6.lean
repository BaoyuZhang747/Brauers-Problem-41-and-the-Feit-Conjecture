import Feit.MarkedUnitaryLeviActionFactorsR6
import Feit.MarkedUnitaryStandardProjectionR6
import Feit.GreenAllRankDomainR6

/-! Literal coefficient action on the actual paired unitary Levi: the
outside factor is GL over K and the middle is the original GU factor.
The source specialization uses the same embedding e for both. -/

noncomputable section
namespace Feit.MarkedUnitaryLeviDomainR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryStandardProjectionR6
open MarkedUnitaryLeviActionFactorsR6 MatrixGraphFrobeniusR3
open FiniteTorusDualLabelsR3 FiniteDualGreenDomainR6 MatrixPrimaryDomainR6 GreenAllRankDomainR6
open FullGreenUnitaryDomainR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (l v : ℕ)

theorem factors_coefficients (tau : K ≃+* K) (g : unitaryLevi F K hquad l v) :
    leviEquiv F K hquad l v (coefficientLevi F K hquad l v tau g) =
      (coefficients tau (leviEquiv F K hquad l v g).1,
        StandardGeneralUnitaryAutomorphismsR3.coefficientAutomorphism F K hquad v tau
          (leviEquiv F K hquad l v g).2) := by
  apply Prod.ext
  · apply Units.ext; rfl
  · apply Subtype.ext
    apply Units.ext
    rfl

variable (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Finite K] [Algebra K L] [Algebra.IsAlgebraic K L]
  (e : K →ₐ[F] L)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

theorem canonical_coefficients (tau : K ≃+* K) (sigma : L ≃+* L)
    (hsK : ∀x,sigma (algebraMap K L x)=algebraMap K L (tau x))
    (hsE : ∀x,sigma (e x)=e (tau x))
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU
      (linearLabels K L (Units.mapEquiv sigma.toMulEquiv) (units_commute_frobenius K L sigma) l a)
      (unitaryLabels F L (Units.mapEquiv sigma.toMulEquiv) (units_commute_inverseFrobenius F L sigma) v b) =
      Irr.automorphism (coefficientLevi F K hquad l v tau)
        (canonical F K L hquad e l v h hb hJordan hGL hGU a b) := by
  apply Irr.ext
  intro g
  obtain ⟨g,rfl⟩ := (coefficientLevi F K hquad l v tau).surjective g
  rw [Irr.automorphism_apply,MulEquiv.symm_apply_apply]
  simp only [canonical_apply,factors_coefficients,
    linearFull_coefficients h hb hJordan hGL K L l tau sigma hsK,
    unitaryFull_coefficients h hb hJordan hGU F K L hquad e v tau sigma hsE,
    Irr.automorphism_apply,MulEquiv.symm_apply_apply]

end Feit.MarkedUnitaryLeviDomainR6
