import Feit.ConductorWidthTraceDim
import Feit.ConductorWidthMonomialRank
import Feit.ConductorWidthMonomialApplication
import Feit.ConductorWidthTraceUniversal

/-! # The actual character's field width equals the binary code dimension

The lower bound follows from the field degree of every actual tuple.
The upper bound uses the universal field-generation theorem and the proved
rank of the actual character-field Galois group.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

include hcop

/-- The `v(χ)=dim(B)` assertion for the explicit metabelian construction. -/
theorem primeCode_fieldWidth (hodd : ∀ i, p i ≠ 2) :
    fieldWidth (primeCodeCharacter p B) = Module.finrank (ZMod 2) B := by
  letI := field_finiteDimensional (primeCode_hasConductor p hcop B hodd)
  apply Nat.le_antisymm ?_ (finrank_le_primeCode_fieldWidth p hcop B hodd)
  have transport (f : primeCodeGroup p B → ℂ)
      (hf : HasCyclotomicConductor (characterField f))
      (heq : (primeCodeOrdinary p B).character = f) :
      letI := field_finiteDimensional hf
      fieldWidth f ≤ Group.rank (characterField f ≃ₐ[ℚ] characterField f) := by
    subst f
    exact Feit.ConductorWidthTrace.fieldWidth_le_galoisGeneratorNumber (primeCodeOrdinary p B)
  have hupper : fieldWidth (primeCodeCharacter p B) ≤
      Group.rank (characterField (primeCodeCharacter p B) ≃ₐ[ℚ]
        characterField (primeCodeCharacter p B)) := by
    exact transport (primeCodeCharacter p B) (primeCode_hasConductor p hcop B hodd)
      (primeCodeOrdinary_character p B)
  exact hupper.trans_eq (primeCode_galois_rank p hcop B hodd)

/-- The same equality attached to the constructed ordinary irreducible
character, rather than only its separately named trace function. -/
theorem primeCodeOrdinary_fieldWidth (hodd : ∀ i, p i ≠ 2) :
    fieldWidth (primeCodeOrdinary p B).character = Module.finrank (ZMod 2) B := by
  simpa only [primeCodeOrdinary_character] using primeCode_fieldWidth p hcop B hodd

end Feit.ConductorWidth.Monomial
