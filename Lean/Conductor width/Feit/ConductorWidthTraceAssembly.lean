import Feit.ConductorWidthTrace
import Feit.ConductorWidthFieldsLocal
import Feit.ConductorWidthBasic
import Feit.ConductorWidthFieldsDual
import Feit.ConductorWidthAveragingSubgroups

/-! # From a dual cover to actual conductor-recovering values

This is the assembly step in the proof of Theorem A. Each dual character
supplies one original character value, and every covered local group forces
the corresponding full prime power into the conductor of the tuple field.
-/

noncomputable section
namespace Feit.ConductorWidthTrace

open ConductorWidth

theorem eq_of_dvd_of_full_prime_powers {c d : ℕ} (hc : 0 < c)
    (hdc : d ∣ c) (h : ∀ p ∈ c.primeFactors, p ^ c.factorization p ∣ d) :
    d = c := by
  apply Nat.dvd_antisymm hdc
  have hd : d ≠ 0 := by
    intro hzero
    subst d
    exact hc.ne' (zero_dvd_iff.mp hdc)
  apply (Nat.factorization_prime_le_iff_dvd hc.ne' hd).mp
  intro p hp
  by_cases hpc : p ∣ c
  · exact (hp.pow_dvd_iff_le_factorization hd).mp
      (h p (hp.mem_primeFactors hpc hc.ne'))
  · simp only [Nat.factorization_eq_zero_of_not_dvd hpc, Nat.zero_le]

theorem valueField_le_tupleField {G : Type*} (f : G → ℂ) {n : ℕ}
    (g : Fin n → G) (i : Fin n) : valueField f (g i) ≤ tupleField f g := by
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  exact mem_characterField (f ∘ g) i

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

/-- A tuple of dual characters covering all actual local groups yields a
tuple of the same length whose conductor is the original conductor. -/
theorem exists_tuple_of_dual_cover {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hcover : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∃ i : Fin n, ∃ σ ∈ localGroup χ.field p, η i σ ≠ 1) :
    ∃ g : Fin n → G, RecoversConductor χ.character g := by
  classical
  choose g hg using fun i => exists_value_stabilizer_le_kernel χ (η i)
  refine ⟨g, ?_⟩
  have hF := χ.hasCyclotomicConductor
  have ht := tupleField_le χ.character g
  have hT := hF.of_le ht
  apply eq_of_dvd_of_full_prime_powers (conductor_pos hF)
    (conductor_dvd_of_field_le ht hF)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpc := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨i, σ, hσ, hη⟩ := hcover p hp
  have hm : σ (ConductorWidthGalois.value χ (g i)) ≠
      ConductorWidthGalois.value χ (g i) := fun heq => hη (hg i σ heq)
  have hfull := (value_full_prime_power_iff_moved hF
    (ConductorWidthGalois.value χ (g i)) hp' hpc).mpr ⟨σ, hσ, hm⟩
  exact hfull.trans (conductor_dvd_of_field_le
    (valueField_le_tupleField χ.character g i) hT)

/-- The logarithmic upper bound is witnessed by actual original values. -/
theorem exists_conductor_recovering_tuple_log2 :
    ∃ n : ℕ, ∃ g : Fin n → G,
      n ≤ Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) ∧
      RecoversConductor χ.character g := by
  letI := field_finiteDimensional χ.hasCyclotomicConductor
  letI := complexDual_finite (A := χ.field ≃ₐ[ℚ] χ.field)
  obtain ⟨n, η, hn, hη⟩ := cover_proper_subgroups_tuple
    (characterConductor χ.character).primeFactors (localAnnihilator χ.field)
    (fun p hp => localAnnihilator_ne_top χ.hasCyclotomicConductor
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  have hcover : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∃ i : Fin n, ∃ σ ∈ localGroup χ.field p, η i σ ≠ 1 := by
    intro p hp
    obtain ⟨i, hi⟩ := hη p hp
    exact ⟨i, (not_mem_annihilator (localGroup χ.field p) (η i)).mp hi⟩
  obtain ⟨g, hg⟩ := exists_tuple_of_dual_cover χ η hcover
  exact ⟨n, g, hn, hg⟩

/-- The conductor-width inequality in Theorem A, with no reference inputs. -/
theorem width_le_log2 :
    width χ.character ≤ Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) := by
  obtain ⟨n, g, hn, hg⟩ := exists_conductor_recovering_tuple_log2 χ
  exact (width_le_of_recovers χ.character g hg).trans hn

/-- The two conductor upper bounds in Theorem A. The field-generation bound
and the sharp primitive constructions are separate assertions. -/
theorem conductor_width_upper_bounds :
    cyclicWidth χ.character ≤ width χ.character ∧
      width χ.character ≤ Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) :=
  ⟨cyclicWidth_le_width χ.character χ.hasCyclotomicConductor, width_le_log2 χ⟩

end Feit.ConductorWidthTrace
