import Feit.TwiceOddOperatorCoverR2
import Feit.VirtualCentralizerTheorem

/-! The original ordinary character in the actual normal subgroup of the
twice-odd operator cover. Fields, degrees, trace restriction, faithfulness
and ambient invariance are transported from the actual original model.
No character, representation or invariance outcome is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddNormalCharacterR2
open TwiceOddOperatorCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

/-- Literal restriction of the faithful operator inclusion to the actual
full outer-preimage group. -/
def representation : Representation ℂ (Ambient χ R hχ hfaithful B) V :=
  (FaithfulInvariantOperatorGroupR2.representation χ R hχ).comp
    (CentralDefectOuterPreimageR2.operatorPreimage χ R hχ hfaithful B).subtype

theorem representation_injective : Function.Injective (representation χ R hχ hfaithful B) :=
  (FaithfulInvariantOperatorGroupR2.representation_injective χ R hχ).comp Subtype.val_injective

@[simp] theorem representation_embedding (t : T) :
    representation χ R hχ hfaithful B
      (CentralDefectOuterPreimageR2.embedding χ R hχ hfaithful B t) = R t :=
  FaithfulInvariantOperatorGroupR2.representation_embedding χ R hχ t

@[simp] theorem representation_normalEquiv (t : T) :
    representation χ R hχ hfaithful B ((normalEquiv χ R hχ hfaithful B t).val) = R t :=
  representation_embedding χ R hχ hfaithful B t

theorem representation_comp_normalEquiv :
    (((representation χ R hχ hfaithful B).comp
      (normal χ R hχ hfaithful B).subtype).comp
        (normalEquiv χ R hχ hfaithful B).toMonoidHom) = R := by
  apply MonoidHom.ext
  intro t
  exact representation_normalEquiv χ R hχ hfaithful B t

def normalCharacter : Irr (normal χ R hχ hfaithful B) :=
  VirtualFiberProduct.pullbackIrr (normalEquiv χ R hχ hfaithful B).symm χ

@[simp] theorem normalCharacter_apply (n : normal χ R hχ hfaithful B) :
    normalCharacter χ R hχ hfaithful B n = χ ((normalEquiv χ R hχ hfaithful B).symm n) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem normalCharacter_normalEquiv (t : T) :
    normalCharacter χ R hχ hfaithful B (normalEquiv χ R hχ hfaithful B t) = χ t := by
  rw [normalCharacter_apply, MulEquiv.symm_apply_apply]

@[simp] theorem normalCharacter_degree :
    (normalCharacter χ R hχ hfaithful B).degree = χ.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

@[simp] theorem normalCharacter_field :
    (normalCharacter χ R hχ hfaithful B).field = χ.field :=
  VirtualCentralizer.pullbackIrr_field _ _

/-- The actual ambient representation affords precisely the transported
original character on the original embedded normal subgroup. -/
theorem representation_normal_character (n : normal χ R hχ hfaithful B) :
    (representation χ R hχ hfaithful B).character n.val =
      normalCharacter χ R hχ hfaithful B n := by
  obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
  rw [normalCharacter_normalEquiv]
  change LinearMap.trace ℂ V
    (representation χ R hχ hfaithful B ((normalEquiv χ R hχ hfaithful B t).val)) = χ t
  rw [representation_normalEquiv]
  exact hχ t

theorem normal_restriction_irreducible : Representation.IsIrreducible
    ((representation χ R hχ hfaithful B).comp (normal χ R hχ hfaithful B).subtype) := by
  apply (isIrreducible_comp_iff_of_surjective _
    (normalEquiv χ R hχ hfaithful B).toMonoidHom
    (normalEquiv χ R hχ hfaithful B).surjective).mp
  rw [representation_comp_normalEquiv]
  infer_instance

/-- Character equality constructs the equivalence to the auxiliary chosen
realization. Consequently that chosen realization is genuinely faithful. -/
theorem normalCharacter_realization_faithful : Function.Injective
    (normalCharacter χ R hχ hfaithful B).realization.representation := by
  let ρ := (normalCharacter χ R hχ hfaithful B).realization.representation
  let S : Representation ℂ (normal χ R hχ hfaithful B) V :=
    (representation χ R hχ hfaithful B).comp (normal χ R hχ hfaithful B).subtype
  let : Representation.IsIrreducible ρ :=
    (normalCharacter χ R hχ hfaithful B).realization.irreducible
  let : Representation.IsIrreducible S := normal_restriction_irreducible χ R hχ hfaithful B
  have he : ρ.character = S.character := by
    funext n
    exact (congrFun (normalCharacter χ R hχ hfaithful B).realization_character n).trans
      (representation_normal_character χ R hχ hfaithful B n).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq ρ S he
  intro n m hnm
  apply Subtype.val_injective
  apply representation_injective χ R hχ hfaithful B
  change S n = S m
  rw [← e.conj_apply_self n, ← e.conj_apply_self m, hnm]

/-- Ambient invariance follows from the actual ambient trace identity. -/
theorem normalCharacter_invariant (g : Ambient χ R hχ hfaithful B)
    (n : normal χ R hχ hfaithful B) :
    normalCharacter χ R hχ hfaithful B
      (conjugationAction (normal χ R hχ hfaithful B) g n) =
        normalCharacter χ R hχ hfaithful B n := by
  rw [← representation_normal_character, ← representation_normal_character]
  exact (representation χ R hχ hfaithful B).char_conj n.val g

end Feit.TwiceOddNormalCharacterR2
