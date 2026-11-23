import Feit.MarkedLinearLeviCharactersR6
import Feit.MarkedLinearParabolicDeterminantR6
import Feit.GreenAllRankActionsR6
import Feit.OrdinaryExternalProductActionsR6

/-! Actual determinant and coefficient actions on the three original marked
GL Levi factors. The repeated outside factor is retained, and the middle
rank may be zero. Return criteria are derived from actual irreducibility and
the proved full canonical label injectivity; no return premise is used. -/

noncomputable section
namespace Feit.MarkedLinearLeviActionFactorsR6
open MarkedLinearParabolicGeometryR6 MarkedLinearLeviFactorsR6
open FiniteTorusDualLabelsR3 FiniteTorusDualOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open GreenAllRankCharactersR6 GreenAllRankActionsR6
open OrdinaryExternalProductIrrR6 OrdinaryExternalProductActionsR6
open DeterminantTorusCharactersR5

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (l v : ℕ)

theorem determinant_factors (g : levi F l v) :
    Matrix.GeneralLinearGroup.det g.val =
      Matrix.GeneralLinearGroup.det (leviEquiv F l v g).1 *
      Matrix.GeneralLinearGroup.det (leviEquiv F l v g).2.1 *
      Matrix.GeneralLinearGroup.det (leviEquiv F l v g).2.2 := by
  obtain ⟨a, rfl⟩ := (leviEquiv F l v).symm.surjective g
  apply Units.ext
  simp only [Matrix.GeneralLinearGroup.det, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.val_mul, leviEquiv_symm_val, MulEquiv.apply_symm_apply,
    assemble, Matrix.det_fromBlocks_zero₂₁, mul_assoc]

def leviLine (ell : Characters (scalarFrobenius F L) 1 ℂ) : levi F l v →* ℂˣ :=
  (linearLine F L (Index l v) ell).comp (levi F l v).subtype

theorem leviLine_factors (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (g : levi F l v) :
    leviLine F L l v ell g =
      linearLine F L (Fin l) ell (leviEquiv F l v g).1 *
      linearLine F L (Fin v) ell (leviEquiv F l v g).2.1 *
      linearLine F L (Fin l) ell (leviEquiv F l v g).2.2 := by
  simp only [leviLine, linearLine, determinantLine, MonoidHom.comp_apply, Subgroup.coe_subtype]
  rw [determinant_factors, map_mul, map_mul, map_mul, map_mul]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)

def canonical (a : LinearLabels F L l) (b : LinearLabels F L v) : Irr (levi F l v) :=
  VirtualFiberProduct.pullbackIrr (leviEquiv F l v)
    (product (linearFull h hb hJordan hGL F L l a)
      (product (linearFull h hb hJordan hGL F L v b)
        (linearFull h hb hJordan hGL F L l a)))

theorem canonical_apply (a : LinearLabels F L l) (b : LinearLabels F L v)
    (g : levi F l v) :
    canonical F L l v h hb hJordan hGL a b g =
      linearFull h hb hJordan hGL F L l a (leviEquiv F l v g).1 *
      linearFull h hb hJordan hGL F L v b (leviEquiv F l v g).2.1 *
      linearFull h hb hJordan hGL F L l a (leviEquiv F l v g).2.2 := by
  rw [canonical, VirtualFiberProduct.pullbackIrr_apply]
  change product _ _ ((leviEquiv F l v g).1, (leviEquiv F l v g).2) = _
  rw [product_apply]
  change _ * product _ _ ((leviEquiv F l v g).2.1, (leviEquiv F l v g).2.2) = _
  rw [product_apply, mul_assoc]

theorem canonical_eq_iff
    (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (a a' : LinearLabels F L l) (b b' : LinearLabels F L v) :
    canonical F L l v h hb hJordan hGL a b =
      canonical F L l v h hb hJordan hGL a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro he
    have hp : product (linearFull h hb hJordan hGL F L l a)
        (product (linearFull h hb hJordan hGL F L v b)
          (linearFull h hb hJordan hGL F L l a)) =
        product (linearFull h hb hJordan hGL F L l a')
        (product (linearFull h hb hJordan hGL F L v b')
          (linearFull h hb hJordan hGL F L l a')) := by
      apply Irr.ext
      intro g
      have hv := congrArg (fun chi : Irr (levi F l v) => chi ((leviEquiv F l v).symm g)) he
      simpa only [canonical, VirtualFiberProduct.pullbackIrr_apply,
        MulEquiv.apply_symm_apply] using hv
    obtain ⟨ha, hbc⟩ := (product_eq_iff _ _ _ _).mp hp
    obtain ⟨hb', _⟩ := (product_eq_iff _ _ _ _).mp hbc
    exact ⟨linearFull_injective h hb hJordan hGL F L hsep l ha,
      linearFull_injective h hb hJordan hGL F L hsep v hb'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem canonical_twist (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (a : LinearLabels F L l) (b : LinearLabels F L v) :
    canonical F L l v h hb hJordan hGL
      (FiniteTorusDeterminantLabelsR5.linearLabels F L l ell a)
      (FiniteTorusDeterminantLabelsR5.linearLabels F L v ell b) =
    (canonical F L l v h hb hJordan hGL a b).twist (leviLine F L l v ell) := by
  apply Irr.ext
  intro g
  simp only [canonical_apply, linearFull_twist, Irr.twist_apply,
    leviLine_factors, Units.val_mul]
  ring

theorem canonical_cyclotomic_apply
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : LinearLabels F L l) (b : LinearLabels F L v) (g : levi F l v) :
    canonical F L l v h hb hJordan hGL
      (FiniteTorusCyclotomicLabelsR6.linearLabels F L l sigma a)
      (FiniteTorusCyclotomicLabelsR6.linearLabels F L v sigma b) g =
      (sigma ((canonical F L l v h hb hJordan hGL a b).closureValue g) : ℂ) := by
  have hc : (canonical F L l v h hb hJordan hGL a b).closureValue g =
      (linearFull h hb hJordan hGL F L l a).closureValue (leviEquiv F l v g).1 *
      (linearFull h hb hJordan hGL F L v b).closureValue (leviEquiv F l v g).2.1 *
      (linearFull h hb hJordan hGL F L l a).closureValue (leviEquiv F l v g).2.2 := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, Irr.closureValue_coe, canonical_apply]
  rw [canonical_apply, linearFull_cyclotomic_apply, linearFull_cyclotomic_apply,
    linearFull_cyclotomic_apply, hc, map_mul, map_mul]
  rfl

theorem canonical_galoisConjugate (hLevi : BrauerRealisationInput (levi F l v))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : LinearLabels F L l) (b : LinearLabels F L v) :
    canonical F L l v h hb hJordan hGL
      (FiniteTorusCyclotomicLabelsR6.linearLabels F L l sigma a)
      (FiniteTorusCyclotomicLabelsR6.linearLabels F L v sigma b) =
      Irr.galoisConjugate hLevi sigma (canonical F L l v h hb hJordan hGL a b) := by
  apply Irr.ext
  intro g
  rw [Irr.galoisConjugate_apply]
  exact canonical_cyclotomic_apply F L l v h hb hJordan hGL sigma a b g

theorem canonical_return_iff
    (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (hLevi : BrauerRealisationInput (levi F l v))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (a : LinearLabels F L l) (b : LinearLabels F L v) :
    Irr.galoisConjugate hLevi sigma (canonical F L l v h hb hJordan hGL a b) =
      (canonical F L l v h hb hJordan hGL a b).twist (leviLine F L l v ell) ↔
      FiniteTorusCyclotomicLabelsR6.linearLabels F L l sigma a =
        FiniteTorusDeterminantLabelsR5.linearLabels F L l ell a ∧
      FiniteTorusCyclotomicLabelsR6.linearLabels F L v sigma b =
        FiniteTorusDeterminantLabelsR5.linearLabels F L v ell b := by
  rw [← canonical_galoisConjugate, ← canonical_twist]
  exact canonical_eq_iff F L l v h hb hJordan hGL hsep _ _ _ _

theorem canonical_selftwist_iff
    (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
    (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (a : LinearLabels F L l) (b : LinearLabels F L v) :
    (canonical F L l v h hb hJordan hGL a b).twist (leviLine F L l v ell) =
      canonical F L l v h hb hJordan hGL a b ↔
      FiniteTorusDeterminantLabelsR5.linearLabels F L l ell a = a ∧
      FiniteTorusDeterminantLabelsR5.linearLabels F L v ell b = b := by
  rw [← canonical_twist]
  exact canonical_eq_iff F L l v h hb hJordan hGL hsep _ _ _ _

end Feit.MarkedLinearLeviActionFactorsR6
