import Feit.MarkedUnitaryLeviLinesR6
import Feit.GreenAllRankActionsR6
import Feit.OrdinaryExternalProductActionsR6

/-! Exact actions and injectivity for the actual paired GU Levi product.
The outside character is GL over K and its determinant line uses the actual
quadratic norm. Both factors allow rank zero. The later source specialization
uses the algebra structure on L supplied by the original embedding e. -/

noncomputable section
namespace Feit.MarkedUnitaryLeviActionFactorsR6
open MarkedUnitaryLeviFactorsR6 MarkedUnitaryLeviLinesR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open GreenAllRankCharactersR6 GreenAllRankActionsR6
open OrdinaryExternalProductIrrR6 OrdinaryExternalProductActionsR6

variable (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K] [Finite K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  [Algebra K L] [Algebra.IsAlgebraic K L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L) (l v : ℕ)
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)

def canonical (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    Irr (unitaryLevi F K hquad l v) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv F K hquad l v)
    (product (linearFull h hb hJordan hGL K L l a)
      (unitaryFull h hb hJordan hGU F K L hquad e v b))

theorem canonical_apply (a : LinearLabels K L l) (b : UnitaryLabels F L v)
    (g : unitaryLevi F K hquad l v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU a b g =
      linearFull h hb hJordan hGL K L l a (leviEquiv F K hquad l v g).1 *
      unitaryFull h hb hJordan hGU F K L hquad e v b (leviEquiv F K hquad l v g).2 := by
  rw [canonical,VirtualFiberProduct.pullbackIrr_apply]
  exact product_apply _ _ _ _

theorem canonical_eq_iff
    (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
    (a a' : LinearLabels K L l) (b b' : UnitaryLabels F L v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU a b =
      canonical F K L hquad e l v h hb hJordan hGL hGU a' b' ↔ a=a' ∧ b=b' := by
  constructor
  · intro he
    have hp : product (linearFull h hb hJordan hGL K L l a)
        (unitaryFull h hb hJordan hGU F K L hquad e v b) =
        product (linearFull h hb hJordan hGL K L l a')
        (unitaryFull h hb hJordan hGU F K L hquad e v b') := by
      apply Irr.ext
      intro g
      have hv := congrArg (fun chi : Irr (unitaryLevi F K hquad l v) =>
        chi ((leviEquiv F K hquad l v).symm g)) he
      simpa only [canonical,VirtualFiberProduct.pullbackIrr_apply,
        MulEquiv.apply_symm_apply] using hv
    obtain ⟨ha,hb'⟩ := (product_eq_iff _ _ _ _).mp hp
    exact ⟨linearFull_injective h hb hJordan hGL K L hsepGL l ha,
      unitaryFull_injective h hb hJordan hGU F K L hquad e hsepGU v hb'⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem canonical_twist (ell : FiniteTorusDualOrbitsR3.Characters (inverseFrobenius F L) 1 ℂ)
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU
      (FiniteTorusDeterminantLabelsR5.linearLabels K L l (outsideEll F K L hquad e ell) a)
      (FiniteTorusDeterminantLabelsR5.unitaryLabels F L v ell b) =
    (canonical F K L hquad e l v h hb hJordan hGL hGU a b).twist
      (leviLine F K L hquad e l v ell) := by
  apply Irr.ext
  intro g
  simp only [canonical_apply,linearFull_twist,unitaryFull_twist,Irr.twist_apply,
    leviLine_coordinates,Units.val_mul]
  ring

theorem canonical_cyclotomic_apply (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) (g : unitaryLevi F K hquad l v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU
      (FiniteTorusCyclotomicLabelsR6.linearLabels K L l sigma a)
      (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L v sigma b) g =
      (sigma ((canonical F K L hquad e l v h hb hJordan hGL hGU a b).closureValue g) : ℂ) := by
  have hc : (canonical F K L hquad e l v h hb hJordan hGL hGU a b).closureValue g =
      (linearFull h hb hJordan hGL K L l a).closureValue (leviEquiv F K hquad l v g).1 *
      (unitaryFull h hb hJordan hGU F K L hquad e v b).closureValue (leviEquiv F K hquad l v g).2 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul,Irr.closureValue_coe,canonical_apply]
  rw [canonical_apply,linearFull_cyclotomic_apply,unitaryFull_cyclotomic_apply,hc,map_mul]
  rfl

theorem canonical_galoisConjugate (hLevi : BrauerRealisationInput (unitaryLevi F K hquad l v))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    canonical F K L hquad e l v h hb hJordan hGL hGU
      (FiniteTorusCyclotomicLabelsR6.linearLabels K L l sigma a)
      (FiniteTorusCyclotomicLabelsR6.unitaryLabels F L v sigma b) =
    Irr.galoisConjugate hLevi sigma (canonical F K L hquad e l v h hb hJordan hGL hGU a b) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply]
  exact canonical_cyclotomic_apply F K L hquad e l v h hb hJordan hGL hGU sigma a b g

theorem canonical_return_iff
    (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
    (hLevi : BrauerRealisationInput (unitaryLevi F K hquad l v))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : FiniteTorusDualOrbitsR3.Characters (inverseFrobenius F L) 1 ℂ)
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    Irr.galoisConjugate hLevi sigma (canonical F K L hquad e l v h hb hJordan hGL hGU a b) =
      (canonical F K L hquad e l v h hb hJordan hGL hGU a b).twist (leviLine F K L hquad e l v ell) ↔
    FiniteTorusCyclotomicLabelsR6.linearLabels K L l sigma a =
      FiniteTorusDeterminantLabelsR5.linearLabels K L l (outsideEll F K L hquad e ell) a ∧
    FiniteTorusCyclotomicLabelsR6.unitaryLabels F L v sigma b =
      FiniteTorusDeterminantLabelsR5.unitaryLabels F L v ell b := by
  rw [← canonical_galoisConjugate,← canonical_twist]
  exact canonical_eq_iff F K L hquad e l v h hb hJordan hGL hGU hsepGL hsepGU _ _ _ _

theorem canonical_selftwist_iff
    (hsepGL : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (hsepGU : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
    (ell : FiniteTorusDualOrbitsR3.Characters (inverseFrobenius F L) 1 ℂ)
    (a : LinearLabels K L l) (b : UnitaryLabels F L v) :
    (canonical F K L hquad e l v h hb hJordan hGL hGU a b).twist (leviLine F K L hquad e l v ell) =
      canonical F K L hquad e l v h hb hJordan hGL hGU a b ↔
    FiniteTorusDeterminantLabelsR5.linearLabels K L l (outsideEll F K L hquad e ell) a=a ∧
    FiniteTorusDeterminantLabelsR5.unitaryLabels F L v ell b=b := by
  rw [← canonical_twist]
  exact canonical_eq_iff F K L hquad e l v h hb hJordan hGL hGU hsepGL hsepGU _ _ _ _

end Feit.MarkedUnitaryLeviActionFactorsR6
