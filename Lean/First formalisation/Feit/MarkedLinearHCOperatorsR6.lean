import Feit.FiniteGroupHCAveragingR6
import Feit.MarkedLinearStandardProjectionR6

/-! Actual ordinary HC operators for the literal three-block GL parabolic.
Its section is the proved block-diagonal inclusion. The restriction is the
actual kernel average and its pairing identity is finite reciprocity. -/

noncomputable section
namespace Feit.MarkedLinearHCOperatorsR6
open MarkedLinearStandardProjectionR6 MarkedLinearLeviFactorsR6
open MarkedLinearParabolicProjectionR6

variable (F : Type*) [Field F] [Finite F] (l v : ℕ)

def diagonalSection : Factors F l v →* standardParabolic F l v (2*l+v) rfl :=
  (parabolicEquiv F l v (2*l+v) rfl).toMonoidHom.comp
    ((leviInclusion F l v).comp (leviEquiv F l v).symm.toMonoidHom)

theorem projection_section (x : Factors F l v) :
    standardProjection F l v (2*l+v) rfl (diagonalSection F l v x) = x := by
  change standardProjection F l v (2*l+v) rfl
    (parabolicEquiv F l v (2*l+v) rfl
      (leviInclusion F l v ((leviEquiv F l v).symm x))) = x
  rw [standardProjection_original]
  change leviEquiv F l v (leviProjection F l v
    (leviInclusion F l v ((leviEquiv F l v).symm x))) = x
  rw [leviProjection_inclusion, MulEquiv.apply_symm_apply]

def restriction (f : (Matrix (Fin (2*l+v)) (Fin (2*l+v)) F)ˣ → ℂ) :
    Factors F l v → ℂ :=
  FiniteGroupHCAveragingR6.restriction (standardParabolic F l v (2*l+v) rfl)
    (standardProjection F l v (2*l+v) rfl) (diagonalSection F l v) f

theorem restriction_irr_conjugate
    (ρ : Irr (Matrix (Fin (2*l+v)) (Fin (2*l+v)) F)ˣ) (a x : Factors F l v) :
    restriction F l v ρ (a*x*a⁻¹) = restriction F l v ρ x :=
  FiniteGroupHCAveragingR6.restriction_irr_conj _ _ _ ρ a x

theorem induced_pairing
    (ρ : Irr (Matrix (Fin (2*l+v)) (Fin (2*l+v)) F)ˣ) (η : Irr (Factors F l v)) :
    characterInnerProduct ρ
      (inducedCharacterFunction (standardParabolic F l v (2*l+v) rfl)
        (fun p => η (standardProjection F l v (2*l+v) rfl p))) =
    characterInnerProduct (restriction F l v ρ) η :=
  FiniteGroupHCAveragingR6.induced_pairing _ _ _ (projection_section F l v) ρ η

end Feit.MarkedLinearHCOperatorsR6
