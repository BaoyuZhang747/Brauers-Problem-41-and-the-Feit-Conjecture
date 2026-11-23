import Feit.TwiceOddNormalCharacterR2
import Feit.TwiceOddSylowCoverR2
import Feit.TwiceOddSourceSelectionR2
import Feit.RestrictionSelectedRationalR2

/-! The selected constituent on the actual normal Sylow subgroup, transported
to the literal source intersection. Its field, degree and genuine restriction
multiplicity are unchanged. The central factor in H = DQ contributes no
conjugation action. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddLowerCharacterR2
open TwiceOddOperatorCoverR2 TwiceOddSylowCoverR2

private theorem cast_equiv_val {G : Type*} [Group G] (N : Subgroup G)
    {P Q : Subgroup N} {M : Subgroup G} (hPQ : P = Q) (e : P ≃* M)
    (he : ∀ x : P, (e x).val = x.val.val) (x : Q) :
    ((cast (congrArg (fun S : Subgroup N => S ≃* M) hPQ) e) x).val = x.val.val := by
  subst Q
  exact he x

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))
  (hZ : Nat.card (Subgroup.center T) = 2)
  (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s)

@[simp] theorem intersectionEquiv_val (x : normalSylow χ R hχ hfaithful B) :
    (intersectionEquiv χ R hχ hfaithful B hZ s hd hs x).val = x.val.val := by
  unfold TwiceOddSylowCoverR2.intersectionEquiv
  apply cast_equiv_val
  · exact Subgroup.inf_subgroupOf_left _ _
  · intro y
    rfl

@[simp] theorem intersectionEquiv_symm_val
    (x : (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B))) :
    ((intersectionEquiv χ R hχ hfaithful B hZ s hd hs).symm x).val.val = x.val := by
  have he := congrArg Subtype.val
    ((intersectionEquiv χ R hχ hfaithful B hZ s hd hs).apply_symm_apply x)
  simpa only [intersectionEquiv_val] using he

def lowerCharacter (ψ : Irr (normalSylow χ R hχ hfaithful B)) :
    Irr (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B)) :=
  VirtualFiberProduct.pullbackIrr (intersectionEquiv χ R hχ hfaithful B hZ s hd hs).symm ψ

@[simp] theorem lowerCharacter_apply (ψ : Irr (normalSylow χ R hχ hfaithful B))
    (x : (N χ R hχ hfaithful B ⊓ lower χ R hχ hfaithful B : Subgroup (E χ R hχ hfaithful B))) :
    lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ x =
      ψ ((intersectionEquiv χ R hχ hfaithful B hZ s hd hs).symm x) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem lowerCharacter_intersectionEquiv
    (ψ : Irr (normalSylow χ R hχ hfaithful B)) (x : normalSylow χ R hχ hfaithful B) :
    lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ
      (intersectionEquiv χ R hχ hfaithful B hZ s hd hs x) = ψ x := by
  rw [lowerCharacter_apply, MulEquiv.symm_apply_apply]

@[simp] theorem lowerCharacter_degree (ψ : Irr (normalSylow χ R hχ hfaithful B)) :
    (lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ).degree = ψ.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

@[simp] theorem lowerCharacter_field (ψ : Irr (normalSylow χ R hχ hfaithful B)) :
    (lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ).field = ψ.field :=
  VirtualCentralizer.pullbackIrr_field _ _

theorem lowerCharacter_pairing (ρ : Irr (N χ R hχ hfaithful B))
    (ψ : Irr (normalSylow χ R hχ hfaithful B)) :
    characterInnerProduct (lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ : _ → ℂ)
      (RestrictionSelectionDomainR2.restrictionValues
        (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) ρ) =
      characterInnerProduct (ψ : _ → ℂ) (fun x => ρ x.val) := by
  rw [← VirtualFiberProduct.pairing_comp_equiv
    (intersectionEquiv χ R hχ hfaithful B hZ s hd hs)]
  congr 1
  · funext x
    exact lowerCharacter_intersectionEquiv χ R hχ hfaithful B hZ s hd hs ψ x
  · funext x
    apply congrArg (fun n : N χ R hχ hfaithful B => ρ n)
    apply Subtype.ext
    exact intersectionEquiv_val χ R hχ hfaithful B hZ s hd hs x

/-- Equality of literal pairings identifies the actual natural Hom
multiplicities on the two subgroup coordinate systems. -/
theorem lowerCharacter_multiplicity (ρ : Irr (N χ R hχ hfaithful B))
    (ψ : Irr (normalSylow χ R hχ hfaithful B)) :
    RestrictionSelectedRationalR2.multiplicity
      (N χ R hχ hfaithful B) (lower χ R hχ hfaithful B) ρ
      (lowerCharacter χ R hχ hfaithful B hZ s hd hs ψ) =
    Module.finrank ℂ (Representation.IntertwiningMap ψ.realization.representation
      (TwiceOddRestrictionScalarsR2.restriction (normalSylow χ R hχ hfaithful B).toSubgroup ρ)) := by
  have hp := lowerCharacter_pairing χ R hχ hfaithful B hZ s hd hs ρ ψ
  rw [RestrictionSelectedRationalR2.multiplicity_pairing] at hp
  have hv : VirtualCharacter.character
      (TwiceOddRestrictionScalarsR2.restrictionVirtual (normalSylow χ R hχ hfaithful B).toSubgroup ρ) =
      (fun x => ρ x.val) := funext (TwiceOddRestrictionScalarsR2.restrictionVirtual_values _ ρ)
  rw [← hv, VirtualCharacter.coefficient_eq_pairing,
    TwiceOddRestrictionScalarsR2.restrictionVirtual,
    OrdinaryVirtualExpansionR2.coefficient_eq_hom_finrank] at hp
  exact_mod_cast hp

end Feit.TwiceOddLowerCharacterR2
