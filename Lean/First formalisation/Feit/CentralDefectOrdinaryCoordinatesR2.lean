import Feit.CentralDefectSylowCoverR2
import Feit.OrdinaryCoordinates

/-! Actual ordinary-character coordinates on the constructed Sylow cover.
The normal character is exactly the original character through normalEquiv.
The ambient character is the trace of the already constructed extension of
the fixed original representation, rather than a newly chosen extension. -/

noncomputable section
namespace Feit.CentralDefectSylowCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

def normalOrdinary : OrdinaryIrreducibleCharacter (normal χ R hχ hfaithful B) :=
  χ.realization.pullbackOfEquiv (normalEquiv χ R hχ hfaithful B).symm

@[simp] theorem normalOrdinary_equiv (t : T) :
    (normalOrdinary χ R hχ hfaithful B).character (normalEquiv χ R hχ hfaithful B t) = χ t := by
  change χ.realization.character ((normalEquiv χ R hχ hfaithful B).symm
    (normalEquiv χ R hχ hfaithful B t)) = χ t
  rw [MulEquiv.symm_apply_apply, Irr.realization_character]

@[simp] theorem normalOrdinary_field :
    (normalOrdinary χ R hχ hfaithful B).field = χ.field :=
  (χ.realization.pullback_field (normalEquiv χ R hχ hfaithful B).symm.toMonoidHom
    (normalEquiv χ R hχ hfaithful B).symm.surjective).trans χ.realization_field

theorem ambient_representation_irreducible :
    Representation.IsIrreducible (representation χ R hχ hfaithful B) :=
  WreathTensor.irreducible_of_comp (representation χ R hχ hfaithful B)
    (normal χ R hχ hfaithful B).subtype

def ambientOrdinary : OrdinaryIrreducibleCharacter (Ambient χ R hχ hfaithful B) :=
  OrdinaryIrreducibleCharacter.ofRepresentation (representation χ R hχ hfaithful B)
    (ambient_representation_irreducible χ R hχ hfaithful B)

@[simp] theorem ambientOrdinary_character :
    (ambientOrdinary χ R hχ hfaithful B).character =
      (representation χ R hχ hfaithful B).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

@[simp] theorem ambientOrdinary_embedding (t : T) :
    (ambientOrdinary χ R hχ hfaithful B).character (embedding χ R hχ hfaithful B t) = χ t := by
  rw [ambientOrdinary_character]
  change LinearMap.trace ℂ V
    (representation χ R hχ hfaithful B (embedding χ R hχ hfaithful B t)) = χ t
  rw [representation_embedding]
  exact hχ t

theorem ambientOrdinary_normal (n : normal χ R hχ hfaithful B) :
    (ambientOrdinary χ R hχ hfaithful B).character n.val =
      (normalOrdinary χ R hχ hfaithful B).character n := by
  obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
  exact (ambientOrdinary_embedding χ R hχ hfaithful B t).trans
    (normalOrdinary_equiv χ R hχ hfaithful B t).symm

end Feit.CentralDefectSylowCoverR2
