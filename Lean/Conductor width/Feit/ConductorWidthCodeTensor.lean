import Feit.ConductorWidthCodeProduct
import Feit.WreathTensorIrreducibility
import Feit.OrdinaryCoordinates

/-! # The actual restricted external tensor representation

Only coordinate restriction irreducibility is an input. The irreducibility
of the full normal tensor and of the code-group restriction is proved.
-/

noncomputable section
namespace Feit.ConductorWidth.CodeProduct
open scoped BigOperators

universe u
variable {n : ℕ} (A : Fin n → Type u) [∀ i, Group (A i)] [∀ i, Finite (A i)]
  (π : ∀ i, A i →* Multiplicative (ZMod 2))
  (B : Submodule (ZMod 2) (Fin n → ZMod 2))
  (η : ∀ i, OrdinaryIrreducibleCharacter (A i))

def codeRepresentation : Representation ℂ (codeSubgroup A π B)
    (Fin (finExternalTensor n A η).dimension → ℂ) :=
  (finExternalTensor n A η).representation.comp (codeSubgroup A π B).subtype

theorem codeRepresentation_character (g : codeSubgroup A π B) :
    (codeRepresentation A π B η).character g = ∏ i, (η i).character (g.val i) :=
  finExternalTensor_character n A η g.val

def normalTensor
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    OrdinaryIrreducibleCharacter (∀ i, (π i).ker) :=
  finExternalTensor n (fun i => (π i).ker) (fun i =>
    OrdinaryIrreducibleCharacter.ofRepresentation
      ((η i).representation.comp (π i).ker.subtype) (hη i))

theorem normalTensor_character
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype))
    (g : ∀ i, (π i).ker) :
    (normalTensor A π η hη).character g = ∏ i, (η i).character (g i).val := by
  rw [normalTensor, finExternalTensor_character]
  apply Finset.prod_congr rfl
  intro i _
  rw [OrdinaryIrreducibleCharacter.ofRepresentation_character]
  rfl

theorem normal_character
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    Representation.character ((codeRepresentation A π B η).comp (normalMap A π B)) =
      (normalTensor A π η hη).character := by
  funext g
  change (codeRepresentation A π B η).character (normalMap A π B g) = _
  rw [codeRepresentation_character, normalTensor_character]
  rfl

theorem normal_irreducible
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    Representation.IsIrreducible ((codeRepresentation A π B η).comp (normalMap A π B)) := by
  let χ := normalTensor A π η hη
  letI : Representation.IsIrreducible χ.representation := χ.irreducible
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    χ.representation ((codeRepresentation A π B η).comp (normalMap A π B))
    (normal_character A π B η hη).symm
  exact isIrreducible_of_representationEquiv e.symm

theorem codeRepresentation_irreducible
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    Representation.IsIrreducible (codeRepresentation A π B η) := by
  letI := normal_irreducible A π B η hη
  exact WreathTensor.irreducible_of_comp (codeRepresentation A π B η) (normalMap A π B)

def codeOrdinary
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    OrdinaryIrreducibleCharacter (codeSubgroup A π B) :=
  OrdinaryIrreducibleCharacter.ofRepresentation (codeRepresentation A π B η)
    (codeRepresentation_irreducible A π B η hη)

@[simp] theorem codeOrdinary_character
    (hη : ∀ i, Representation.IsIrreducible ((η i).representation.comp (π i).ker.subtype)) :
    (codeOrdinary A π B η hη).character = (codeRepresentation A π B η).character :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

end Feit.ConductorWidth.CodeProduct
