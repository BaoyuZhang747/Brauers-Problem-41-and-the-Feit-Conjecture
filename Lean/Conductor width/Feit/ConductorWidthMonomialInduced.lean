import Feit.ConductorWidthMonomialCoind
import Feit.ConductorWidthMonomialApplication

/-! # The constructed ordinary irreducible is induced from a linear character -/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable {I : Type*} [Fintype I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (B : Submodule Code.F₂ (I → Code.F₂))

/-- Literal induced-character certification of monomiality for the actual
constructed irreducible character. -/
theorem primeCode_induced_linear :
    ∃ H : Subgroup (primeCodeGroup p B), ∃ ψ : OrdinaryIrreducibleCharacter H,
      ψ.degree = 1 ∧ (primeCodeOrdinary p B).character =
        inducedCharacterFunction H ψ.character := by
  classical
  rw [primeCodeOrdinary_character]
  exact signedCharacter_induced_linear (∏ i, p i)
    (fun s a => codeSigns p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B s a)

end Feit.ConductorWidth.Monomial
