import Feit.ConductorWidthUnitaryOuterBase
import Feit.ConductorWidthCodeCertification

/-! Precisely the actual character inputs still needed for the original
unitary factors. Degree and irreducibility imply all primitive/nontrivial
conditions used by the code construction; group properties are already proved. -/

noncomputable section
namespace Feit.ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

theorem restriction_degree (η : OrdinaryIrreducibleCharacter (Outer q))
    (hη : Representation.IsIrreducible (η.representation.comp (parity q).ker.subtype)) :
    (OrdinaryIrreducibleCharacter.ofRepresentation
      (η.representation.comp (parity q).ker.subtype) hη).degree = η.degree := by
  simp [OrdinaryIrreducibleCharacter.degree]

theorem restriction_primitive (hq : Admissible q)
    (η : OrdinaryIrreducibleCharacter (Outer q))
    (hη : Representation.IsIrreducible (η.representation.comp (parity q).ker.subtype))
    (hd : η.degree = q * (q - 1)) :
    (OrdinaryIrreducibleCharacter.ofRepresentation
      (η.representation.comp (parity q).ker.subtype) hη).IsPrimitive :=
  base_character_primitive q hq _ ((restriction_degree q η hη).trans hd)

theorem restriction_nontrivial (hq : Admissible q)
    (η : OrdinaryIrreducibleCharacter (Outer q))
    (hη : Representation.IsIrreducible (η.representation.comp (parity q).ker.subtype))
    (hd : η.degree = q * (q - 1)) :
    (fun x : (parity q).ker => η.character x.val) ≠ fun _ => 1 := by
  have h := base_character_nontrivial q hq
    (OrdinaryIrreducibleCharacter.ofRepresentation
      (η.representation.comp (parity q).ker.subtype) hη)
    ((restriction_degree q η hη).trans hd)
  rw [OrdinaryIrreducibleCharacter.ofRepresentation_character] at h
  exact h

end Feit.ConductorWidthUnitary
