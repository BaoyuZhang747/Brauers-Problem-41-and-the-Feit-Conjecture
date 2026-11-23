import Feit.DeterminantRestrictionCountsR4
import Feit.OrdinarySelectorCoordinateTransportR6

/-! The original subgroup inclusion and the actual homomorphism kernel give
the same parabolic intersection, with literal inclusion squares. Characters,
restriction pairings, fields, normalizers and properness are transported through
this constructed equivalence. No character comparison is a premise. -/

noncomputable section
namespace Feit.OrdinaryKernelSubgroupCoordinatesR6
open DeterminantRestrictionCountsR4

variable {G H A : Type} [Group G] [Group H] [Group A]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker = j.range) (P : Subgroup G)

def subgroupEquiv : P.comap j ≃* P.subgroupOf δ.ker :=
  InductionTransport.subgroupEquiv (kernelEquiv δ j hj hker)
    (P.comap j) (P.subgroupOf δ.ker) (fun _ => Iff.rfl)

@[simp] theorem subgroupEquiv_val (x : P.comap j) :
    (subgroupEquiv δ j hj hker P x).val = kernelEquiv δ j hj hker x.val := rfl

@[simp] theorem subgroupEquiv_original (x : P.comap j) :
    (subgroupEquiv δ j hj hker P x).val.val = j x.val := rfl

@[simp] theorem subgroupEquiv_symm_original (x : P.subgroupOf δ.ker) :
    j ((subgroupEquiv δ j hj hker P).symm x).val = x.val.val :=
  kernelEquiv_symm_val δ j hj hker x.val

theorem subgroup_image :
    (P.comap j).map (kernelEquiv δ j hj hker).toMonoidHom = P.subgroupOf δ.ker := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨(kernelEquiv δ j hj hker).symm x,?_,(kernelEquiv δ j hj hker).apply_symm_apply x⟩
    change j ((kernelEquiv δ j hj hker).symm x) ∈ P
    rw [kernelEquiv_symm_val]
    exact hx

def lowerCharacter (beta : Irr (P.comap j)) : Irr (P.subgroupOf δ.ker) :=
  VirtualFiberProduct.pullbackIrr (subgroupEquiv δ j hj hker P).symm beta

@[simp] theorem lowerCharacter_original (beta : Irr (P.comap j)) (x : P.comap j) :
    lowerCharacter δ j hj hker P beta (subgroupEquiv δ j hj hker P x) = beta x := by
  simp only [lowerCharacter,VirtualFiberProduct.pullbackIrr_apply,MulEquiv.symm_apply_apply]

theorem lowerCharacter_field (beta : Irr (P.comap j)) :
    (lowerCharacter δ j hj hker P beta).field = beta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

def originalCharacter (beta : Irr (P.subgroupOf δ.ker)) : Irr (P.comap j) :=
  VirtualFiberProduct.pullbackIrr (subgroupEquiv δ j hj hker P) beta

@[simp] theorem originalCharacter_apply (beta : Irr (P.subgroupOf δ.ker)) (x : P.comap j) :
    originalCharacter δ j hj hker P beta x = beta (subgroupEquiv δ j hj hker P x) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

theorem originalCharacter_field (beta : Irr (P.subgroupOf δ.ker)) :
    (originalCharacter δ j hj hker P beta).field = beta.field :=
  VirtualCentralizer.pullbackIrr_field _ _

theorem lower_originalCharacter (beta : Irr (P.subgroupOf δ.ker)) :
    lowerCharacter δ j hj hker P (originalCharacter δ j hj hker P beta) = beta := by
  apply Irr.ext
  intro x
  simp only [lowerCharacter,originalCharacter,VirtualFiberProduct.pullbackIrr_apply,
    MulEquiv.apply_symm_apply]

theorem normalizer_original (x : H) :
    kernelEquiv δ j hj hker x ∈ Subgroup.normalizer (P.subgroupOf δ.ker : Set δ.ker) ↔
      x ∈ Subgroup.normalizer (P.comap j : Set H) := by
  have h := OrdinarySelectorCoordinateTransportR6.normalizer_mem_iff
    (kernelEquiv δ j hj hker) (P.comap j) x
  simpa only [OrdinarySelectorCoordinateTransportR6.upper,subgroup_image] using h

include hj hker in
theorem self_normalizing (hP : Subgroup.normalizer (P.comap j : Set H) = P.comap j) :
    Subgroup.normalizer (P.subgroupOf δ.ker : Set δ.ker) = P.subgroupOf δ.ker := by
  ext x
  obtain ⟨x,rfl⟩ := (kernelEquiv δ j hj hker).surjective x
  rw [normalizer_original,hP]
  rfl

include hj hker in
theorem proper (hP : P.comap j ≠ ⊤) : P.subgroupOf δ.ker ≠ ⊤ := by
  intro he
  apply hP
  apply top_unique
  intro x _
  have hx : kernelEquiv δ j hj hker x ∈ P.subgroupOf δ.ker := by rw [he]; trivial
  exact hx

variable [Finite G] [Finite H]

theorem restriction_pairing (theta : Irr H) (beta : Irr (P.comap j)) :
    characterInnerProduct (lowerCharacter δ j hj hker P beta : P.subgroupOf δ.ker → ℂ)
      ((kernelCharacter δ j hj hker theta : δ.ker → ℂ) ∘ (P.subgroupOf δ.ker).subtype) =
    characterInnerProduct (beta : P.comap j → ℂ)
      ((theta : H → ℂ) ∘ (P.comap j).subtype) := by
  have h := VirtualFiberProduct.pairing_comp_equiv (subgroupEquiv δ j hj hker P)
    (lowerCharacter δ j hj hker P beta : P.subgroupOf δ.ker → ℂ)
    ((kernelCharacter δ j hj hker theta : δ.ker → ℂ) ∘ (P.subgroupOf δ.ker).subtype)
  change characterInnerProduct
    (fun x => lowerCharacter δ j hj hker P beta (subgroupEquiv δ j hj hker P x))
    (fun x => kernelCharacter δ j hj hker theta (subgroupEquiv δ j hj hker P x).val) = _ at h
  have hleft : (fun x => lowerCharacter δ j hj hker P beta
      (subgroupEquiv δ j hj hker P x)) = (beta : P.comap j → ℂ) := by
    funext x
    exact lowerCharacter_original δ j hj hker P beta x
  have hright : (fun x => kernelCharacter δ j hj hker theta
      (subgroupEquiv δ j hj hker P x).val) =
      (theta : H → ℂ) ∘ (P.comap j).subtype := by
    funext x
    exact kernelCharacter_original δ j hj hker theta x.val
  rw [hleft,hright] at h
  exact h.symm

theorem liesAbove_iff (theta : Irr H) (beta : Irr (P.comap j)) :
    Irr.LiesAbove (P.subgroupOf δ.ker).subtype (lowerCharacter δ j hj hker P beta)
      (kernelCharacter δ j hj hker theta) ↔
    Irr.LiesAbove (P.comap j).subtype beta theta := by
  unfold Irr.LiesAbove
  rw [restriction_pairing]

theorem original_pairing (theta : Irr H) (beta : Irr (P.subgroupOf δ.ker)) :
    characterInnerProduct (originalCharacter δ j hj hker P beta : P.comap j → ℂ)
      ((theta : H → ℂ) ∘ (P.comap j).subtype) =
    characterInnerProduct (beta : P.subgroupOf δ.ker → ℂ)
      ((kernelCharacter δ j hj hker theta : δ.ker → ℂ) ∘ (P.subgroupOf δ.ker).subtype) := by
  rw [← restriction_pairing δ j hj hker P theta,lower_originalCharacter]

end Feit.OrdinaryKernelSubgroupCoordinatesR6
