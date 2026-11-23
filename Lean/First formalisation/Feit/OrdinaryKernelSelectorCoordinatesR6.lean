import Feit.OrdinaryKernelSubgroupCoordinatesR6
import Feit.OrdinarySelectorSupplementTransportR6

/-! The full character stabilizer and the same matched cover are transported
from literal kernel coordinates to the original subgroup. The constructed
lower-character pullback retains its actual values and the exact lower
intersection. No stabilizer, field, or selected-character comparison is assumed. -/

noncomputable section
namespace Feit.OrdinaryKernelSelectorCoordinatesR6
open DeterminantRestrictionCountsR4 OrdinaryKernelSubgroupCoordinatesR6
open SelectorStabilizerGeometryR2 SelectorAutomorphismGeometryR2

section Transport
variable {B C : Type} [Group B] [Group C]

private theorem full_innerProduct_square (e : B ≃* C)
    (U : Subgroup B) (V : Subgroup C) (eU : U ≃* V)
    (hU : ∀ u, (eU u).val=e u.val) (eta : Irr U) (zeta : Irr V)
    (heta : ∀ u, zeta (eU u)=eta u) (theta : Irr B) (psi : Irr C)
    (hchar : ∀ x, theta x=psi (e x))
    (hproduct : InnerProduct (automorphisms theta) (lowerAutomorphisms theta U eta)) :
    InnerProduct (automorphisms psi) (lowerAutomorphisms psi V zeta) := by
  have hV : V=OrdinarySelectorCoordinateTransportR6.upper e U := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu⟩ := eU.surjective ⟨x,hx⟩
      exact ⟨u.val,u.property,(hU u).symm.trans (congrArg Subtype.val hu)⟩
    · rintro ⟨u,hu,rfl⟩
      exact (hU ⟨u,hu⟩) ▸ (eU ⟨u,hu⟩).property
  cases hV
  have heU : eU=OrdinarySelectorCoordinateTransportR6.upperEquiv e U := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    exact hU u
  subst eU
  have hz : zeta=OrdinarySelectorCoordinateTransportR6.eta e U eta := by
    apply Irr.ext
    intro v
    obtain ⟨u,rfl⟩ := (OrdinarySelectorCoordinateTransportR6.upperEquiv e U).surjective v
    rw [heta,OrdinarySelectorCoordinateTransportR6.eta_original]
  subst zeta
  exact OrdinarySelectorSupplementTransportR6.full_innerProduct_transport
    e U eta theta psi hchar hproduct
end Transport

variable {G H A : Type} [Group G] [Group H] [Group A]
  (δ : G →* A) (j : H →* G) (hj : Function.Injective j)
  (hker : δ.ker=j.range) (P : Subgroup G)
  (theta : Irr H) (beta : Irr (P.subgroupOf δ.ker))

theorem full_innerProduct_original
    (hproduct : InnerProduct (automorphisms (kernelCharacter δ j hj hker theta))
      (lowerAutomorphisms (kernelCharacter δ j hj hker theta) (P.subgroupOf δ.ker) beta)) :
    InnerProduct (automorphisms theta)
      (lowerAutomorphisms theta (P.comap j) (originalCharacter δ j hj hker P beta)) := by
  apply full_innerProduct_square (kernelEquiv δ j hj hker).symm
    (P.subgroupOf δ.ker) (P.comap j) (subgroupEquiv δ j hj hker P).symm
    (fun _ => rfl) beta (originalCharacter δ j hj hker P beta)
    _ (kernelCharacter δ j hj hker theta) theta
    (fun x => VirtualFiberProduct.pullbackIrr_apply _ _ x) hproduct
  intro u
  simp only [originalCharacter_apply,MulEquiv.apply_symm_apply]

def originalRealization
    (Q : CyclotomicMatchedPairRealization δ.ker
      (kernelCharacter δ j hj hker theta).realization
      (automorphisms (kernelCharacter δ j hj hker theta))) :
    CyclotomicMatchedPairRealization H theta.realization (automorphisms theta) :=
  SelectorRealizationCoordinatesR3.transport (kernelEquiv δ j hj hker).symm
    (kernelCharacter δ j hj hker theta) theta
    (fun x => VirtualFiberProduct.pullbackIrr_apply _ _ x) Q

theorem matched_original
    (Q : CyclotomicMatchedPairRealization δ.ker
      (kernelCharacter δ j hj hker theta).realization
      (automorphisms (kernelCharacter δ j hj hker theta)))
    (E : P.subgroupOf δ.ker ≃* (Q.normal ⊓ Q.lower : Subgroup Q.ambient))
    (hE : ∀ u, Q.normalEquiv ⟨(E u).val,(E u).property.1⟩=u.val)
    (htrace : ∀ u, Q.pair.alpha.character (E u)=beta u) :
    ∃ E0 : P.comap j ≃* ((originalRealization δ j hj hker theta Q).normal ⊓
        (originalRealization δ j hj hker theta Q).lower :
          Subgroup (originalRealization δ j hj hker theta Q).ambient),
      (∀ u, (originalRealization δ j hj hker theta Q).normalEquiv
        ⟨(E0 u).val,(E0 u).property.1⟩=u.val) ∧
      (∀ u, (originalRealization δ j hj hker theta Q).pair.alpha.character (E0 u)=
        originalCharacter δ j hj hker P beta u) := by
  refine ⟨(subgroupEquiv δ j hj hker P).trans E,?_,?_⟩
  · intro u
    change (kernelEquiv δ j hj hker).symm
      (Q.normalEquiv ⟨(E (subgroupEquiv δ j hj hker P u)).val,
        (E (subgroupEquiv δ j hj hker P u)).property.1⟩)=u.val
    rw [hE,subgroupEquiv_val,MulEquiv.symm_apply_apply]
  · intro u
    change Q.pair.alpha.character (E (subgroupEquiv δ j hj hker P u))=
      originalCharacter δ j hj hker P beta u
    rw [originalCharacter_apply]
    exact htrace (subgroupEquiv δ j hj hker P u)

end Feit.OrdinaryKernelSelectorCoordinatesR6
