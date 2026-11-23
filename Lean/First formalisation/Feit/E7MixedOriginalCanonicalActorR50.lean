import Feit.CoinducedAutomorphismTransportR13
import Feit.E7MixedOriginalAmbientCoordinatesR49
import Feit.E7MixedOriginalNormalCoordinatesR49

/-! Restrict the SAME positive field automorphism to the original derived
subgroup. Its generator square is literal, and the exact order follows from
faithfulness of the original natural action. No restriction-order or action
square conclusion is supplied as a separate source hypothesis. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalCanonicalActorR50
open E7MixedQuotientCocycleR48 E7MixedOriginalAmbientCoordinatesR49
  E7MixedOriginalNormalCoordinatesR49 CoinducedAutomorphismTransportR13

variable {D : Type} [Group D] (phi : MulAut D)

theorem derived_stable :
    (commutator D).map phi.toMonoidHom=commutator D :=
  Subgroup.characteristic_iff_map_eq.mp
    (inferInstance : (commutator D).Characteristic) phi

def phiS : MulAut (commutator D) :=
  subgroupEquiv phi (commutator D) (commutator D) (derived_stable phi)

@[simp] theorem phiS_val (s : commutator D) :
    (phiS phi s : D)=phi (s : D) := rfl

variable (f : ℕ) (horder : orderOf phi=f)

theorem original_generator_square (s : commutator D) :
    action phi f horder (Multiplicative.ofAdd (1 : ZMod f)) (s : D)=
      (phiS phi s : D) := by
  rw [action_generator]
  rfl

variable (N : Subgroup (D ⋊[action phi f horder] Cf f)) [N.Normal]
  (hN : N=(commutator D).map
    (SemidirectProduct.inl : D →* D ⋊[action phi f horder] Cf f))

theorem original_action_generator :
    originalAction (commutator D) f (action phi f horder) N hN
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod f)))=phiS phi := by
  ext s
  exact (originalAction_field (commutator D) f (action phi f horder) N hN
    (Multiplicative.ofAdd (1 : ZMod f)) s).trans
      (original_generator_square phi f horder s)

theorem original_restricted_order
    (hfaithful : Function.Injective
      (originalAction (commutator D) f (action phi f horder) N hN)) :
    orderOf (phiS phi)=f := by
  let fieldAction : Cf f →* MulAut (commutator D) :=
    (originalAction (commutator D) f (action phi f horder) N hN).comp
      SemidirectProduct.inr
  have hinj : Function.Injective fieldAction :=
    hfaithful.comp SemidirectProduct.inr_injective
  have hgen : fieldAction (Multiplicative.ofAdd (1 : ZMod f))=phiS phi :=
    original_action_generator phi f horder N hN
  rw [←hgen]
  exact (orderOf_injective fieldAction hinj _).trans
    ((orderOf_ofAdd_eq_addOrderOf (1 : ZMod f)).trans (ZMod.addOrderOf_one f))

set_option pp.maxSteps 20000 in
#check derived_stable
set_option pp.maxSteps 20000 in
#check phiS
set_option pp.maxSteps 20000 in
#check phiS_val
set_option pp.maxSteps 20000 in
#check original_generator_square
set_option pp.maxSteps 20000 in
#check original_action_generator
set_option pp.maxSteps 20000 in
#check original_restricted_order
end Feit.E7MixedOriginalCanonicalActorR50
