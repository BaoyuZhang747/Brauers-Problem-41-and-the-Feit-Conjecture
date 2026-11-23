import Feit.ConductorWidthSupersolvable
import Feit.ConductorWidthMonomialPrimeStructure

/-! Supersolvability of the actual prime-code group used in Proposition 4.5,
certified by a finite series normal in the original group with cyclic factors. -/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators

variable {I : Type*} [Fintype I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (B : Submodule Code.F₂ (I → Code.F₂))

theorem primeCode_hasCyclicNormalSeries (hodd : ∀ i, p i ≠ 2) :
    HasCyclicNormalSeries (primeCodeGroup p B) := by
  letI := primeCodeScalar_normal p B
  letI := primeCodeScalar_isCyclic p B hodd
  exact hasCyclicNormalSeries_of_cyclicByAbelian (primeCodeScalar p B)
    (primeCode_commutator_le_scalar p B)

end Feit.ConductorWidth.Monomial
