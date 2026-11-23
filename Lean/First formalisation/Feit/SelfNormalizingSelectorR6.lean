import Feit.SourceSelectorMatchedPairR2

/-! A self-normalizing source subgroup is exactly its character stabilizer.
The actual isotypic lower character is the original character, transported
along the literal subgroup equality. No character-field identity is assumed. -/

noncomputable section
namespace Feit.SelfNormalizingSelectorR6
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (U : Subgroup N) (eta : Irr U)
  (hnorm : Subgroup.normalizer (U : Set N)=U)

include hnorm in
theorem originalLower_eq : originalLower U eta=U := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    exact (show Subgroup.normalizer (U : Set N) ≤ U from le_of_eq hnorm) y.val.property
  · intro x hx
    exact ⟨IsotypicStabilizerTraceR2.subgroupInclusion U eta ⟨x,hx⟩,rfl⟩

def originalEquiv : originalLower U eta ≃* U :=
  MulEquiv.subgroupCongr (originalLower_eq U eta hnorm)

@[simp] theorem originalEquiv_val (x : originalLower U eta) :
    (originalEquiv U eta hnorm x).val=x.val := rfl

theorem originalEquiv_stabilizer (x : originalLower U eta) :
    (stabilizerEquivOriginal U eta).symm x=
      IsotypicStabilizerTraceR2.subgroupInclusion U eta (originalEquiv U eta hnorm x) := by
  apply (stabilizerEquivOriginal U eta).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rfl

theorem beta_original (R : Representation ℂ N V)
    (hmult : characterInnerProduct (eta : U → ℂ) (R.character ∘ U.subtype)=1)
    (x : originalLower U eta) :
    beta R U eta hmult x=eta (originalEquiv U eta hnorm x) := by
  rw [beta_apply]
  change (IsotypicStabilizerTraceR2.representation R U eta).character
    ((stabilizerEquivOriginal U eta).symm x)=_
  rw [originalEquiv_stabilizer U eta hnorm]
  exact IsotypicStabilizerTraceR2.restriction_character R U eta hmult _

include hnorm in
theorem beta_field_eq (R : Representation ℂ N V)
    (hmult : characterInnerProduct (eta : U → ℂ) (R.character ∘ U.subtype)=1) :
    (beta R U eta hmult).field=eta.field := by
  change characterField (beta R U eta hmult : originalLower U eta → ℂ)=_
  rw [show (beta R U eta hmult : originalLower U eta → ℂ)=
    (fun x => eta (originalEquiv U eta hnorm x)) from
      funext (beta_original U eta hnorm R hmult)]
  exact characterField_comp_eq_of_surjective (eta : U → ℂ)
    (originalEquiv U eta hnorm) (originalEquiv U eta hnorm).surjective

end Feit.SelfNormalizingSelectorR6
