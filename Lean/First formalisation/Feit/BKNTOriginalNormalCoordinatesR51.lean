import Feit.BKNTOriginalGeometryR51
import Feit.MatchedRealizationOriginalCoordinatesR2

/-! Identify the restricted ordinary normal group with the prescribed X.
The exact character and whole conjugation image are transported through the
literal semidirect embedding, preparing the final original-source endpoint. -/
noncomputable section
namespace Feit.BKNTOriginalNormalCoordinatesR51
open BKNT BKNTOriginalGeometryR51

universe u
variable {X : Type u} [Group X] [Finite X]
  (χ : OrdinaryIrreducibleCharacter X) (C : InductiveCharacterCertificate χ)

def originalNormalEquiv : ordinaryNormal χ C ≃* X :=
  (BKNTRestrictedGeometryR51.normalEquiv (inductiveNormal χ C.subgroup)
    (normalCharacter χ C)).symm.trans (inductiveNormalEquiv χ C.subgroup).symm

theorem original_normal_character (n : ordinaryNormal χ C) :
    (BKNTRestrictedGeometryR51.normalCharacter (N := inductiveNormal χ C.subgroup)
      (θ := normalCharacter χ C)).character n =
        χ.character (originalNormalEquiv χ C n) := rfl

theorem original_normal_action :
    (MulAut.congr (originalNormalEquiv χ C)).toMonoidHom.comp
      (conjugationAction (ordinaryNormal χ C)) =
        BKNTOriginalAmbientR51.originalAction χ C.subgroup := by
  ext g x
  rfl

theorem original_normal_full_actor :
    (conjugationImage (ordinaryNormal χ C)).map
      (MulAut.congr (originalNormalEquiv χ C)).toMonoidHom = χ.automorphismStabilizer := by
  change (conjugationAction (ordinaryNormal χ C)).range.map _ = _
  rw [← MonoidHom.range_comp, original_normal_action,
    BKNTOriginalAmbientR51.originalAction_range χ C]

end Feit.BKNTOriginalNormalCoordinatesR51

run_cmd do
  for n in [``Feit.BKNTOriginalNormalCoordinatesR51.original_normal_character,
      ``Feit.BKNTOriginalNormalCoordinatesR51.original_normal_action,
      ``Feit.BKNTOriginalNormalCoordinatesR51.original_normal_full_actor] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
