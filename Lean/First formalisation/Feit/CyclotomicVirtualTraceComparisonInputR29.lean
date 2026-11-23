import Feit.VirtualDeterminantGalois
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A precise universal trace comparison from Brauer induction.
Serre, Linear Representations of Finite Groups, Theorem 20 (pp. 78–79)
and the characteristic-zero scope at the start of Chapter 12 (p. 90)
give the following standard consequence. Express an actual character
over an algebraically closed characteristic-zero field as an integral
sum of induced degree-one characters. Their root-of-unity values lift
through the prescribed cyclotomic embedding, and the induction trace
formula transports the same sum to the complex virtual character ring.

This is an independent input predicate with no inhabitant. It assumes
no extension, return equation, cohomological module or comparison of the
whole coefficient field with C. Algebraic closedness is a visible
conjunct so its source scope is retained in the actual definition. -/
noncomputable section

namespace Feit.CyclotomicVirtualTraceComparisonInputR29

set_option Elab.async false

/-- Every literal finite-dimensional trace has a complex virtual character
with the same values under the prescribed cyclotomic embedding. -/
def Input (A Ω : Type*) [Group A] [Finite A] [Field Ω] [CharZero Ω]
    (j : cyclotomicClosure →ₐ[ℚ] Ω) : Prop :=
  IsAlgClosed Ω ∧
    ∀ (d : ℕ) (R : Representation Ω A (Fin d → Ω)),
      ∃ beta : VirtualCharacter A, ∀ g : A,
        j (VirtualCharacter.closureCharacter beta g) = R.character g

#check Input

end Feit.CyclotomicVirtualTraceComparisonInputR29
