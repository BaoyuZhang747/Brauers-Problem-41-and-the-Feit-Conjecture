import Feit.CharacterTypes
import Feit.CharacterTransport
import Feit.SimpleRepresentationClasses

/-! The ordinary index in an integral basic set is the literal finite subset
of actual irreducible trace characters. Inverse pullback constructs its left
action from actual group automorphisms. Finiteness follows from the finite
simple classes of the group algebra; no arbitrary index/action or character
table is supplied. This is the action step in upper_field_detector.tex 3--6,
20--21, 34--47 and two_prime_extensions.tex 35--58. -/

noncomputable section
namespace Feit

namespace Irr

variable {G : Type} [Group G] [Finite G]

/-- The actual simple-module class of a chosen realization. -/
def simpleClass (χ : Irr G) : SimpleRepresentationClasses.Class ℂ G := by
  letI : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  exact SimpleRepresentationClasses.classOf χ.realization.representation

theorem simpleClass_injective : Function.Injective (simpleClass (G := G)) := by
  intro χ ψ h
  let : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  let : Representation.IsIrreducible ψ.realization.representation := ψ.realization.irreducible
  change SimpleRepresentationClasses.classOf χ.realization.representation =
    SimpleRepresentationClasses.classOf ψ.realization.representation at h
  have hc := Representation.char_iso
    (SimpleRepresentationClasses.equivClassOf χ.realization.representation)
  have hd := Representation.char_iso
    (SimpleRepresentationClasses.equivClassOf ψ.realization.representation)
  rw [h] at hc
  apply Irr.ext
  intro g
  exact congrFun (χ.realization_character.symm.trans
    (hc.trans (hd.symm.trans ψ.realization_character))) g

instance : Finite (Irr G) := Finite.of_injective simpleClass simpleClass_injective

end Irr

namespace Irr

variable {G : Type} [Group G]

/-- Inverse pullback is the left-action convention. -/
def automorphism (a : MulAut G) (χ : Irr G) : Irr G :=
  ofOrdinary (χ.realization.pullbackOfEquiv a.symm)

@[simp] theorem automorphism_apply (a : MulAut G) (χ : Irr G) (g : G) :
    automorphism a χ g = χ (a.symm g) :=
  congrFun χ.realization_character (a.symm g)

@[simp] theorem automorphism_one (χ : Irr G) : automorphism 1 χ = χ := by
  ext g
  rw [automorphism_apply]
  rfl

theorem automorphism_mul (a b : MulAut G) (χ : Irr G) :
    automorphism (a * b) χ = automorphism a (automorphism b χ) := by
  ext g
  simp only [automorphism_apply]
  rfl

instance : MulAction (MulAut G) (Irr G) where
  smul := automorphism
  one_smul := automorphism_one
  mul_smul := automorphism_mul

@[simp] theorem smul_apply (a : MulAut G) (χ : Irr G) (g : G) :
    (a • χ) g = χ (a.symm g) := automorphism_apply a χ g

theorem automorphism_eq_self_iff (a : MulAut G) (χ : Irr G) :
    automorphism a χ = χ ↔ ∀ g, χ (a g) = χ g := by
  constructor
  · intro h g
    have hv := congrArg (fun ψ : Irr G => ψ (a g)) h
    simpa only [automorphism_apply, MulEquiv.symm_apply_apply] using hv.symm
  · intro h
    ext g
    have hv := h (a.symm g)
    simpa only [automorphism_apply, MulEquiv.apply_symm_apply] using hv.symm

end Irr

namespace OrdinaryCharacterAction

variable {G P : Type} [Group G] [Group P]
  (a : P →* MulAut G)

/-- The action on actual ordinary characters induced by a group action. -/
abbrev action : MulAction P (Irr G) := MulAction.compHom (Irr G) a

theorem action_apply (p : P) (χ : Irr G) (g : G) :
    letI := action a
    (p • χ) g = χ ((a p).symm g) := Irr.automorphism_apply (a p) χ g

/-- The literal basic-set carrier, not an assumed finite indexing family. -/
abbrev Selected (B : Set (Irr G)) := ULift.{0} {χ : Irr G // χ ∈ B}

instance [Finite G] (B : Set (Irr G)) : Fintype (Selected B) := Fintype.ofFinite _
instance (B : Set (Irr G)) : DecidableEq (Selected B) := Classical.decEq _

def selectedCharacter {B : Set (Irr G)} (i : Selected B) : Irr G := i.down.val

theorem selectedCharacter_injective (B : Set (Irr G)) :
    Function.Injective (selectedCharacter (B := B)) := by
  intro i j h
  apply ULift.ext
  exact Subtype.ext h

@[simp] theorem selectedCharacter_mem {B : Set (Irr G)} (i : Selected B) :
    selectedCharacter i ∈ B := i.down.property

def selectedElement (B : Set (Irr G)) (χ : Irr G) (hχ : χ ∈ B) : Selected B := ⟨⟨χ, hχ⟩⟩

@[simp] theorem selectedCharacter_selectedElement (B : Set (Irr G)) (χ : Irr G)
    (hχ : χ ∈ B) : selectedCharacter (selectedElement B χ hχ) = χ := rfl

/-- Stability is tested on the actual inverse-pullback character. -/
def IsStable (B : Set (Irr G)) : Prop :=
  ∀ p χ, χ ∈ B → Irr.automorphism (a p) χ ∈ B

abbrev selectedAction (B : Set (Irr G)) (hB : IsStable a B) : MulAction P (Selected B) where
  smul p i := ⟨⟨Irr.automorphism (a p) i.down.val, hB p i.down.val i.down.property⟩⟩
  one_smul i := by
    apply ULift.ext
    apply Subtype.ext
    change Irr.automorphism (a 1) i.down.val = i.down.val
    rw [map_one, Irr.automorphism_one]
  mul_smul p q i := by
    apply ULift.ext
    apply Subtype.ext
    change Irr.automorphism (a (p * q)) i.down.val =
      Irr.automorphism (a p) (Irr.automorphism (a q) i.down.val)
    rw [map_mul, Irr.automorphism_mul]

theorem selectedCharacter_smul (B : Set (Irr G)) (hB : IsStable a B)
    (p : P) (i : Selected B) :
    letI := selectedAction a B hB
    selectedCharacter (p • i) = Irr.automorphism (a p) (selectedCharacter i) := rfl

theorem selectedCharacter_smul_apply (B : Set (Irr G)) (hB : IsStable a B)
    (p : P) (i : Selected B) (g : G) :
    letI := selectedAction a B hB
    selectedCharacter (p • i) g = selectedCharacter i ((a p).symm g) :=
  Irr.automorphism_apply (a p) (selectedCharacter i) g

theorem selected_fixed_iff (B : Set (Irr G)) (hB : IsStable a B)
    (p : P) (i : Selected B) :
    letI := selectedAction a B hB
    p • i = i ↔ ∀ g, selectedCharacter i (a p g) = selectedCharacter i g := by
  let := selectedAction a B hB
  rw [← (selectedCharacter_injective B).eq_iff, selectedCharacter_smul]
  exact Irr.automorphism_eq_self_iff (a p) (selectedCharacter i)

theorem selectedElement_fixed_of_invariant (B : Set (Irr G)) (hB : IsStable a B)
    (χ : Irr G) (hχ : χ ∈ B) (hinv : ∀ p g, χ (a p g) = χ g) :
    letI := selectedAction a B hB
    ∀ p : P, p • selectedElement B χ hχ = selectedElement B χ hχ := by
  intro p
  exact (selected_fixed_iff a B hB p (selectedElement B χ hχ)).mpr (hinv p)

end OrdinaryCharacterAction
end Feit
