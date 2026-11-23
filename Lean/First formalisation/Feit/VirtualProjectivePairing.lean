import Feit.VirtualProjectiveInflation
import Feit.CentralCocycleIntersection

/-! The literal source characters and pairing on a finite central cocycle cover. -/

noncomputable section
namespace Feit.VirtualProjective
open CentralCocycleExtension

variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)

def normalCharacter (χ : Irr N) : Irr (normal N α) :=
  VirtualFiberProduct.pullbackIrr (normalEquiv N α).symm χ

def intersectionCharacter (θ : Irr (N.subgroupOf H)) :
    Irr ((normal N α).subgroupOf (lower N α H)) :=
  VirtualFiberProduct.pullbackIrr (intersectionEquiv N α H) θ

@[simp] theorem normalCharacter_apply (χ : Irr N) (n : normal N α) :
    normalCharacter N α χ n = χ ((normalEquiv N α).symm n) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem intersectionCharacter_apply (θ : Irr (N.subgroupOf H))
    (m : (normal N α).subgroupOf (lower N α H)) :
    intersectionCharacter N α H θ m = θ (intersectionEquiv N α H m) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem normalCharacter_field (χ : Irr N) :
    (normalCharacter N α χ).field = χ.field :=
  VirtualCentralizer.pullbackIrr_field _ _

@[simp] theorem intersectionCharacter_field (θ : Irr (N.subgroupOf H)) :
    (intersectionCharacter N α H θ).field = θ.field :=
  VirtualCentralizer.pullbackIrr_field _ _

theorem fiberMap_normalProduct
    (x : normal N α × (normal N α).subgroupOf (lower N α H)) :
    fiberMap N α H
      (VirtualDiagonalCentralizer.normalProductInclusion (normal N α) (lower N α H) x) =
    VirtualDiagonalCentralizer.normalProductInclusion N H
      ((normalEquiv N α).symm x.1, intersectionEquiv N α H x.2) := by
  apply Subtype.ext
  apply Prod.ext
  · exact (normalEquiv_symm_base N α x.1).symm
  · rfl

variable [Finite A] [Finite Z]

/-- The original integral multiplicity pairing is unchanged on the genuine cover. -/
theorem inflatedBeta_pairing
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (χ : Irr N) (θ : Irr (N.subgroupOf H))
    (β : VirtualCharacter (VirtualDiagonalCentralizer.Quotient N H hC)) :
    characterInnerProduct
      (fun x : normal N α × (normal N α).subgroupOf (lower N α H) =>
        VirtualCharacter.character
          (VirtualCharacter.inflate
            (VirtualDiagonalCentralizer.quotientMap (normal N α) (lower N α H)
              (centralizer_normal_le_lower N α H hC))
            (VirtualDiagonalCentralizer.quotientMap_surjective (normal N α) (lower N α H)
              (centralizer_normal_le_lower N α H hC))
            (inflatedBeta N α H hC β))
          (VirtualDiagonalCentralizer.normalProductInclusion (normal N α) (lower N α H) x))
      (fun x => normalCharacter N α χ x.1 * star (intersectionCharacter N α H θ x.2)) =
    characterInnerProduct
      (fun x : N × N.subgroupOf H => VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
        (VirtualDiagonalCentralizer.normalProductInclusion N H x))
      (fun x => χ x.1 * star (θ x.2)) := by
  let e := (normalEquiv N α).symm.prodCongr (intersectionEquiv N α H)
  have hf (x : normal N α × (normal N α).subgroupOf (lower N α H)) :
      VirtualCharacter.character
        (VirtualCharacter.inflate
          (VirtualDiagonalCentralizer.quotientMap (normal N α) (lower N α H)
            (centralizer_normal_le_lower N α H hC))
          (VirtualDiagonalCentralizer.quotientMap_surjective (normal N α) (lower N α H)
            (centralizer_normal_le_lower N α H hC))
          (inflatedBeta N α H hC β))
        (VirtualDiagonalCentralizer.normalProductInclusion (normal N α) (lower N α H) x) =
      VirtualCharacter.character
        (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
          (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
        (VirtualDiagonalCentralizer.normalProductInclusion N H (e x)) := by
    rw [inflatedBeta_on_fiber, fiberMap_normalProduct]
    rfl
  simp only [hf, normalCharacter_apply, intersectionCharacter_apply]
  have h := VirtualFiberProduct.pairing_comp_equiv e
    (fun x : N × N.subgroupOf H => VirtualCharacter.character
      (VirtualCharacter.inflate (VirtualDiagonalCentralizer.quotientMap N H hC)
        (VirtualDiagonalCentralizer.quotientMap_surjective N H hC) β)
      (VirtualDiagonalCentralizer.normalProductInclusion N H x))
    (fun x => χ x.1 * star (θ x.2))
  have hp (x : normal N α × (normal N α).subgroupOf (lower N α H)) :
      (e x).1 = (normalEquiv N α).symm x.1 := rfl
  have hq (x : normal N α × (normal N α).subgroupOf (lower N α H)) :
      (e x).2 = intersectionEquiv N α H x.2 := rfl
  simpa only [hp, hq] using h

end Feit.VirtualProjective
