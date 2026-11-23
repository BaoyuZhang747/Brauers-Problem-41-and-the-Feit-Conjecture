import Feit.ConductorWidthPrimeSeries
import Feit.ConductorWidthMonomialInduced
import Feit.ConductorWidthTraceV

/-! The full metabelian realization proposition. This uses the actual finite
matrix group and actual irreducible character; monomiality is literal induction
from an ordinary linear character, and supersolvability is an explicit normal
series with cyclic factors. No reference-input or realization hypotheses occur. -/
noncomputable section
namespace Feit.ConductorWidth.Monomial
open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

include hcop

theorem metabelian_realization (hodd : ∀ i, p i ≠ 2) (hB : Code.FullSupport B) :
    ∃ χ : OrdinaryIrreducibleCharacter (primeCodeGroup p B),
      Function.Injective χ.representation ∧
      (∃ H : Subgroup (primeCodeGroup p B), ∃ ψ : OrdinaryIrreducibleCharacter H,
        ψ.degree = 1 ∧ χ.character = inducedCharacterFunction H ψ.character) ∧
      HasCyclicNormalSeries (primeCodeGroup p B) ∧
      derivedSeries (primeCodeGroup p B) 2 = ⊥ ∧
      characterConductor χ.character = ∏ i, p i ∧
      width χ.character = Code.coveringDimension B ∧
      cyclicWidth χ.character = Code.coveringDimension B ∧
      fieldWidth χ.character = Module.finrank (ZMod 2) B := by
  have hfaith : Function.Injective (primeCodeOrdinary p B).representation := by
    intro g h hgh
    apply codeRepresentation_faithful (∏ i, p i) p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B
    exact ((Module.finBasis ℂ (UnitIndex (∏ i, p i) → ℂ)).equivFun.conjAlgEquiv ℂ).injective hgh
  refine ⟨primeCodeOrdinary p B, hfaith,
    primeCode_induced_linear p B, primeCode_hasCyclicNormalSeries p B hodd,
    primeCode_metabelian p B hodd, ?_⟩
  obtain ⟨hc, hw, hcw⟩ := primeCode_widths p hcop B hodd hB
  simpa only [primeCodeOrdinary_character] using
    And.intro hc (And.intro hw (And.intro hcw (primeCode_fieldWidth p hcop B hodd)))

end Feit.ConductorWidth.Monomial
