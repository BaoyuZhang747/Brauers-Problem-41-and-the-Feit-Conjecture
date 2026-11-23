import Feit.ConductorWidthTraceSupport
import Feit.ConductorWidthLcm
import Feit.LinearCharacters

/-! # Widths from proved support formulas for actual character values

The two premises are concrete trace facts to be proved for each construction:
every element's whole cyclic value field lies in a support cyclotomic field,
and each codeword is realised by one actual value with that exact conductor.
Neither premise assumes a width, the full character conductor, a global label
homomorphism, nor uniqueness of a normal-form label.
-/

noncomputable section
namespace Feit.ConductorWidthTraceCode

open Feit.ConductorWidth Feit.ConductorWidth.Code

variable {G I : Type*} [Group G] [Finite G] [Fintype I]
    (χ : OrdinaryIrreducibleCharacter G)
    (B : Submodule F₂ (I → F₂)) (p : I → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hB : FullSupport B)
    (hcyc : ∀ g : G, ∃ b : B,
      cyclicValueField χ.character g ≤ cyclotomicField (supportProduct p b))
    (hval : ∀ b : B, ∃ g : G,
      conductor (valueField χ.character g) = supportProduct p b)

include hp hinj hB hcyc hval

theorem characterConductor_eq_total : characterConductor χ.character = ∏ i, p i := by
  classical
  have hupper : χ.field ≤ cyclotomicField (∏ i, p i) := by
    apply characterField_le_iff.mpr
    intro g
    obtain ⟨b, hb⟩ := hcyc g
    have hmem : χ.character g ∈ cyclicValueField χ.character g := by
      simpa only [cyclicValueField, zpow_one] using
        mem_characterField (fun j : ℤ => χ.character (g ^ j)) 1
    exact cyclotomicField_le_of_dvd (supportProduct_dvd_total p b) (hb hmem)
  apply Nat.dvd_antisymm
    (conductor_dvd_cyclotomic_index (Finset.prod_pos fun i _ => (hp i).pos) hupper)
  apply total_dvd_of_each_prime p hp hinj
  intro i
  obtain ⟨b, hb⟩ := hB i
  obtain ⟨g, hg⟩ := hval b
  have hi := (prime_dvd_supportProduct_iff p hp hinj b i).mpr hb
  rw [← hg] at hi
  exact hi.trans (conductor_dvd_of_field_le (valueField_le χ.character g)
    χ.hasCyclotomicConductor)

theorem width_le_coveringDimension : width χ.character ≤ coveringDimension B := by
  classical
  have hfull := characterConductor_eq_total χ B p hp hinj hB hcyc hval
  obtain ⟨w, hw⟩ := (wordsCover_iff_width_le hB (coveringDimension B)).mpr le_rfl
  choose g hg using fun j => hval (w j)
  apply width_le_of_recovers χ.character g
  change conductor (tupleField χ.character g) = characterConductor χ.character
  rw [hfull]
  apply Nat.dvd_antisymm
  · rw [← hfull]
    exact conductor_dvd_of_field_le (tupleField_le χ.character g) χ.hasCyclotomicConductor
  · apply total_dvd_of_each_prime p hp hinj
    intro i
    obtain ⟨j, hj⟩ := hw i
    have hi := (prime_dvd_supportProduct_iff p hp hinj (w j) i).mpr hj
    rw [← hg j] at hi
    have hle : valueField χ.character (g j) ≤ tupleField χ.character g := by
      apply IntermediateField.adjoin_le_iff.mpr
      exact Set.singleton_subset_iff.mpr (mem_characterField (χ.character ∘ g) j)
    exact hi.trans (conductor_dvd_of_field_le hle
      (χ.hasCyclotomicConductor.of_le (tupleField_le χ.character g)))

theorem coveringDimension_le_cyclicWidth : coveringDimension B ≤ cyclicWidth χ.character := by
  classical
  have hfull := characterConductor_eq_total χ B p hp hinj hB hcyc hval
  obtain ⟨g, hg⟩ := cyclicWidth_attained χ.character χ.hasCyclotomicConductor
  choose b hb using fun j => hcyc (g j)
  apply (wordsCover_iff_width_le hB _).mp
  refine ⟨b, fun i => ?_⟩
  have hi : p i ∣ conductor (cyclicTupleField χ.character g) := by
    rw [hg, hfull]
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  rw [cyclic_tuple_conductor_eq_lcm χ.character χ.hasCyclotomicConductor g] at hi
  have hprod := hi.trans (Finset.lcm_dvd (fun j hj =>
    Finset.dvd_prod_of_mem (fun j => conductor (cyclicValueField χ.character (g j))) hj))
  obtain ⟨j, _, hj⟩ := (hp i).prime.dvd_finsetProd_iff
    (fun j => conductor (cyclicValueField χ.character (g j))) |>.mp hprod
  have hs := hj.trans (conductor_dvd_cyclotomic_index
    (supportProduct_pos p hp (b j)) (hb j))
  exact ⟨j, (prime_dvd_supportProduct_iff p hp hinj (b j) i).mp hs⟩

/-- Application bridge for the actual primitive and metabelian constructions.
The trace premises must be discharged by the corresponding concrete model. -/
theorem widths_eq_coveringDimension :
    characterConductor χ.character = ∏ i, p i ∧
      width χ.character = coveringDimension B ∧
      cyclicWidth χ.character = coveringDimension B := by
  have hupper := width_le_coveringDimension χ B p hp hinj hB hcyc hval
  have hlower := coveringDimension_le_cyclicWidth χ B p hp hinj hB hcyc hval
  have hcyclic := cyclicWidth_le_width χ.character χ.hasCyclotomicConductor
  exact ⟨characterConductor_eq_total χ B p hp hinj hB hcyc hval,
    Nat.le_antisymm hupper (hlower.trans hcyclic),
    Nat.le_antisymm (hcyclic.trans hupper) hlower⟩

end Feit.ConductorWidthTraceCode
