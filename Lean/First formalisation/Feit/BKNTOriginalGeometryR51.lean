import Feit.BKNTRestrictedGeometryR51
import Feit.BKNTOriginalAmbientR51

/-! Original certificate application of the ordinary-inertia geometry.
The certificate's actual U≠X proves the strict intersection; all product,
centralizer and full-character-actor conclusions refer to the SAME ambient.
No geometric conclusion is supplied as a new hypothesis. -/

noncomputable section
namespace Feit.BKNTOriginalGeometryR51
open BKNT

universe u
variable {X : Type u} [Group X] [Finite X]
  (χ : OrdinaryIrreducibleCharacter X) (C : InductiveCharacterCertificate χ)

theorem original_intersection_lt :
    inductiveNormal χ C.subgroup ⊓ inductiveLower χ C.subgroup <
      inductiveNormal χ C.subgroup := by
  apply lt_of_le_of_ne inf_le_left
  intro he
  apply C.proper
  apply top_unique
  intro x _
  have hx : SemidirectProduct.inl x ∈
      inductiveNormal χ C.subgroup ⊓ inductiveLower χ C.subgroup := by
    rw [he]
    exact ⟨x, rfl⟩
  exact hx.2

abbrev normalCharacter := BKNTOriginalAmbientR51.normalCharacter χ C.subgroup
abbrev ordinaryAmbient := BKNTOriginalAmbientR51.ordinaryAmbient χ C.subgroup
abbrev ordinaryNormal := BKNTRestrictedGeometryR51.normal
  (inductiveNormal χ C.subgroup) (normalCharacter χ C)
abbrev ordinaryLower := BKNTRestrictedGeometryR51.lower
  (inductiveNormal χ C.subgroup) (inductiveLower χ C.subgroup) (normalCharacter χ C)

theorem original_geometry :
    ordinaryNormal χ C ⊔ ordinaryLower χ C = ⊤ ∧
    Subgroup.centralizer (ordinaryNormal χ C : Set (ordinaryAmbient χ C)) ≤
      ordinaryLower χ C ∧
    ordinaryNormal χ C ⊓ ordinaryLower χ C < ordinaryNormal χ C ∧
    (BKNTOriginalAmbientR51.originalAction χ C.subgroup).range = χ.automorphismStabilizer := by
  refine ⟨?_, ?_, ?_, BKNTOriginalAmbientR51.originalAction_range χ C⟩
  · exact BKNTRestrictedGeometryR51.normal_sup_lower
      (C.character.pullbackOfEquiv (inductiveLowerNormalEquiv χ C.subgroup).symm) C.comparison
  · exact BKNTRestrictedGeometryR51.centralizer_le_lower
      (C.character.pullbackOfEquiv (inductiveLowerNormalEquiv χ C.subgroup).symm) C.comparison
  · exact BKNTRestrictedGeometryR51.intersection_lt (original_intersection_lt χ C)

end Feit.BKNTOriginalGeometryR51

run_cmd do
  for n in [``Feit.BKNTOriginalGeometryR51.original_intersection_lt,
      ``Feit.BKNTOriginalGeometryR51.original_geometry] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
