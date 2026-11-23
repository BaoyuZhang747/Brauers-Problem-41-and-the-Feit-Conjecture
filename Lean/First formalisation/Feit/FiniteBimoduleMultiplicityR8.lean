import Feit.FiniteBimoduleContractionR8
import Feit.OrdinaryExternalProductIrrR6

/-! The literal chi tensor dual(beta) constituent of an actual virtual
bimodule trace. A signed contraction identity derives its signed multiplicity
by checked ordinary orthogonality; it is not a supplied multiplicity input. -/
noncomputable section
namespace Feit.FiniteBimoduleMultiplicityR8
open FiniteBimoduleContractionR8 OrdinaryExternalProductIrrR6
variable {N M : Type} [Group N] [Group M] [Finite N] [Finite M]

def dualIrr (beta : Irr M) : Irr M :=
  Irr.ofOrdinary (OrdinaryIrreducibleCharacter.ofRepresentation
    beta.realization.representation.dual (by
      let := beta.realization.irreducible
      exact VirtualFiberProduct.dual_irreducible beta.realization.representation))

theorem dualIrr_apply (beta : Irr M) (m : M) : dualIrr beta m=star (beta m) := by
  simp only [dualIrr, Irr.coe_ofOrdinary,
    OrdinaryIrreducibleCharacter.ofRepresentation_character,
    Representation.char_dual]
  change beta.realization.character m⁻¹=star (beta m)
  rw [beta.realization_character, VirtualFiberProduct.irr_inv]

def constituent (chi : Irr N) (beta : Irr M) : Irr (N×M) := product chi (dualIrr beta)

theorem constituent_apply (chi : Irr N) (beta : Irr M) (n : N) (m : M) :
    constituent chi beta (n,m)=chi n*star (beta m) := by
  rw [constituent, product_apply, dualIrr_apply]

theorem coefficient_pairing (v : VirtualCharacter (N×M)) (chi : Irr N) (beta : Irr M) :
    (v (constituent chi beta):ℂ)=
      characterInnerProduct (chi:N→ℂ) (contract (VirtualCharacter.character v) (beta:M→ℂ)) := by
  rw [pairing_conjugate, ← VirtualCharacter.coefficient_eq_pairing]
  congr 1
  funext x
  exact constituent_apply chi beta x.1 x.2

theorem coefficient_of_signed_contraction (v : VirtualCharacter (N×M))
    (chi : Irr N) (beta : Irr M) (z : ℤ)
    (h : contract (VirtualCharacter.character v) (beta:M→ℂ)=fun n => (z:ℂ)*chi n) :
    v (constituent chi beta)=z := by
  have he := coefficient_pairing v chi beta
  rw [h, ← VirtualCharacter.character_single, VirtualCharacter.coefficient_eq_pairing] at he
  simpa only [Finsupp.single_eq_same] using (Int.cast_injective he)
end Feit.FiniteBimoduleMultiplicityR8
