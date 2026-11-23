import Feit.ConductorWidthMonomialValues
import Feit.ConductorWidthProductConductor
import Feit.ConductorWidthBasic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Exact conductors of the constructed character and its codeword values

All fields are literal rational subfields of the complex numbers. The
prime products come from the actual CRT/Gauss character construction.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

theorem adjoin_rational_mul (r : ℚ) (hr : r ≠ 0) (z : ℂ) :
    IntermediateField.adjoin ℚ {(r : ℂ) * z} = IntermediateField.adjoin ℚ {z} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hxz : x = (r : ℂ) * z := Set.mem_singleton_iff.mp hx
    subst x
    exact mul_mem ((IntermediateField.adjoin ℚ {z}).algebraMap_mem r)
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hxz : x = z := Set.mem_singleton_iff.mp hx
    subst x
    have hz : (r : ℂ) * z ∈ IntermediateField.adjoin ℚ {(r : ℂ) * z} :=
      IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
    have h := (IntermediateField.adjoin ℚ {(r : ℂ) * z}).div_mem hz
      ((IntermediateField.adjoin ℚ {(r : ℂ) * z}).algebraMap_mem r)
    simpa [hr] using h

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p))

include hcop
theorem primeCoordinates_injective : Function.Injective p := by
  intro i j hij
  by_contra hne
  have h : p i ≠ p j := (Nat.coprime_primes (Fact.out : (p i).Prime)
    (Fact.out : (p j).Prime)).mp (hcop hne)
  exact h hij

def binaryProductField (b : I → ZMod 2) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {binaryProduct (gaussFactor p hcop) b}

theorem binaryProduct_conductor (hodd : ∀ i, p i ≠ 2) (b : I → ZMod 2) :
    conductor (binaryProductField p hcop b) = ∏ i ∈ binarySupport b, p i := by
  rw [binaryProductField, binaryProduct_eq_support]
  exact Feit.ConductorWidthProductConductor.conductor_adjoin_product
    (binarySupport b) p (gaussFactor p hcop) (fun i _ => Fact.out)
    (primeCoordinates_injective p hcop).injOn
    (fun i _ => gaussFactor_mem p hcop i)
    (fun i _ => gaussFactor_irrational p hcop hodd i)

theorem binaryProduct_mem_cyclotomic (b : I → ZMod 2) :
    binaryProduct (gaussFactor p hcop) b ∈ cyclotomicField (∏ i, p i) := by
  apply (cyclotomicField (∏ i, p i)).prod_mem
  intro i _
  apply pow_mem
  exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
    (gaussFactor_mem p hcop i)

variable (B : Submodule Code.F₂ (I → Code.F₂))

theorem primeCode_characterField_le (hodd : ∀ i, p i ≠ 2) :
    characterField (primeCodeCharacter p B) ≤ cyclotomicField (∏ i, p i) := by
  apply characterField_le_iff.mpr
  intro g
  obtain ⟨s, r, hr⟩ := every_character_value p hcop B hodd g
  rw [hr]
  exact mul_mem ((cyclotomicField (∏ i, p i)).algebraMap_mem r)
    (binaryProduct_mem_cyclotomic p hcop _)

theorem primeCode_hasConductor (hodd : ∀ i, p i ≠ 2) :
    HasCyclotomicConductor (characterField (primeCodeCharacter p B)) :=
  ⟨∏ i, p i, NeZero.pos _, primeCode_characterField_le p hcop B hodd⟩

theorem every_codeword_field_occurs (hodd : ∀ i, p i ≠ 2) (s : Multiplicative B) :
    ∃ g : primeCodeGroup p B, valueField (primeCodeCharacter p B) g =
      binaryProductField p hcop (s.toAdd : I → Code.F₂) := by
  obtain ⟨g, r, hr, hg⟩ := every_codeword_occurs p hcop B hodd s
  refine ⟨g, ?_⟩
  rw [valueField, hg]
  exact adjoin_rational_mul r hr _

/-- The conductor of the actual faithful irreducible character is exactly
the prescribed product when the original code has full support. -/
theorem primeCode_conductor (hodd : ∀ i, p i ≠ 2) (hB : Code.FullSupport B) :
    characterConductor (primeCodeCharacter p B) = ∏ i, p i := by
  apply Nat.dvd_antisymm
  · exact conductor_dvd_cyclotomic_index (NeZero.pos _)
      (primeCode_characterField_le p hcop B hodd)
  · apply Fintype.prod_dvd_of_isRelPrime
      (fun i j hij => Nat.coprime_iff_isRelPrime.mp (hcop hij))
    intro i
    obtain ⟨s, hs⟩ := hB i
    obtain ⟨g, hg⟩ := every_codeword_field_occurs p hcop B hodd (Multiplicative.ofAdd s)
    have hdiv := conductor_dvd_of_field_le (valueField_le (primeCodeCharacter p B) g)
      (primeCode_hasConductor p hcop B hodd)
    rw [hg, binaryProduct_conductor p hcop hodd] at hdiv
    apply dvd_trans _ hdiv
    apply Finset.dvd_prod_of_mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hs⟩

end Feit.ConductorWidth.Monomial
