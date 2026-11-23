import Feit.OrdinaryUniformSelectorGeometryR6

/-! The common central kernel is the kernel of the actual normalized
original character and its selected beta, identified with the genuine
unit-valued central-character kernel. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.NormalizedCentralKernelR6
open SourceSelectorCoverR2 SelectorStabilizerGeometryR2 OrdinaryUniformSelectorGeometryR6

variable {G : Type} [Group G] [Finite G] (χ : Irr G)

theorem normalized_center (z : Subgroup.center G) :
    χ z.val / χ 1=(χ.realization.centralCharacter z:ℂ) := by
  rw [Irr.apply_one χ]
  simpa only [χ.realization_character,Irr.degree] using
    (χ.realization.centralCharacter_coe_eq_character_div_degree z).symm

def normalizedKernelEquiv :
    {z : Subgroup.center G // χ z.val/χ 1=1} ≃ χ.realization.centralCharacter.ker where
  toFun z := ⟨z.val,by
    change χ.realization.centralCharacter z.val=1
    apply Units.ext
    simpa only [normalized_center χ,Units.val_one] using z.property⟩
  invFun z := ⟨z.val,by
    rw [normalized_center]
    have hz : χ.realization.centralCharacter z.val=1 := z.property
    rw [hz,Units.val_one]⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem normalized_kernel_card :
    Nat.card {z : Subgroup.center G // χ z.val/χ 1=1}=Nat.card χ.realization.centralCharacter.ker :=
  Nat.card_congr (normalizedKernelEquiv χ)

variable (U : Subgroup G) (η : Irr U)
  (hmult : characterInnerProduct (η : U→ℂ)
    (χ.realization.representation.character ∘ U.subtype)=1)

def betaKernelEquiv :
    {z : Subgroup.center G // beta χ.realization.representation U η hmult (centerInclusion U η z)/
      beta χ.realization.representation U η hmult 1=1} ≃ χ.realization.centralCharacter.ker :=
  (Equiv.subtypeEquivRight (fun z => by rw [beta_normalized_center U η χ hmult z])).trans
    (normalizedKernelEquiv χ)

theorem beta_kernel_card :
    Nat.card {z : Subgroup.center G // beta χ.realization.representation U η hmult (centerInclusion U η z)/
      beta χ.realization.representation U η hmult 1=1}=Nat.card χ.realization.centralCharacter.ker :=
  Nat.card_congr (betaKernelEquiv χ U η hmult)

end Feit.NormalizedCentralKernelR6
