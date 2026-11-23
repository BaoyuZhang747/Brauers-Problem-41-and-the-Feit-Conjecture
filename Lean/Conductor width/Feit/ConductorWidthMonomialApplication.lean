import Feit.ConductorWidthMonomialPowers
import Feit.ConductorWidthMonomialConductor
import Feit.ConductorWidthTraceCode
import Feit.OrdinaryCoordinates

/-! # The actual irreducible character has the binary code's exact widths

The finite group, irreducibility, trace formulas, and value conductors are
all proved for the explicit signed monomial construction. The only data
are the binary code and its distinct odd coordinate primes.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule Code.F₂ (I → Code.F₂))

/-- The constructed trace is afforded by an actual ordinary irreducible character. -/
def primeCodeOrdinary : OrdinaryIrreducibleCharacter (primeCodeGroup p B) :=
  OrdinaryIrreducibleCharacter.ofRepresentation
    (codeRepresentation (∏ i, p i) p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B)
    (codeRepresentation_irreducible (∏ i, p i) p (fun _ => Fact.out)
      (fun i => Finset.dvd_prod_of_mem p (Finset.mem_univ i)) B)

@[simp] theorem primeCodeOrdinary_character :
    (primeCodeOrdinary p B).character = primeCodeCharacter p B :=
  OrdinaryIrreducibleCharacter.ofRepresentation_character _ _

theorem binaryProductField_le_support (b : I → Code.F₂) :
    binaryProductField p hcop b ≤ cyclotomicField (Code.supportProduct p b) := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  have hxz : x = binaryProduct (gaussFactor p hcop) b := Set.mem_singleton_iff.mp hx
  subst x
  rw [binaryProduct_eq_support]
  apply (cyclotomicField (Code.supportProduct p b)).prod_mem
  intro i hi
  exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p hi)
    (gaussFactor_mem p hcop i)

include hcop

theorem primeCode_cyclic_support (hodd : ∀ i, p i ≠ 2) (g : primeCodeGroup p B) :
    ∃ b : B, cyclicValueField (primeCodeCharacter p B) g ≤
      cyclotomicField (Code.supportProduct p b) := by
  obtain ⟨s, hs⟩ := cyclic_values_in_one_code_field p hcop B hodd g
  exact ⟨s.toAdd, hs.trans (binaryProductField_le_support p hcop _)⟩

theorem primeCode_value_support (hodd : ∀ i, p i ≠ 2) (b : B) :
    ∃ g : primeCodeGroup p B, conductor (valueField (primeCodeCharacter p B) g) =
      Code.supportProduct p b := by
  obtain ⟨g, hg⟩ := every_codeword_field_occurs p hcop B hodd (Multiplicative.ofAdd b)
  refine ⟨g, ?_⟩
  rw [hg, binaryProduct_conductor p hcop hodd]
  rfl

theorem primeCode_widths (hodd : ∀ i, p i ≠ 2) (hB : Code.FullSupport B) :
    characterConductor (primeCodeCharacter p B) = ∏ i, p i ∧
    width (primeCodeCharacter p B) = Code.coveringDimension B ∧
    cyclicWidth (primeCodeCharacter p B) = Code.coveringDimension B := by
  have h := Feit.ConductorWidthTraceCode.widths_eq_coveringDimension
    (primeCodeOrdinary p B) B p (fun _ => Fact.out)
    (primeCoordinates_injective p hcop) hB
    (by simpa only [primeCodeOrdinary_character] using primeCode_cyclic_support p hcop B hodd)
    (by simpa only [primeCodeOrdinary_character] using primeCode_value_support p hcop B hodd)
  simpa only [primeCodeOrdinary_character] using h

end Feit.ConductorWidth.Monomial
