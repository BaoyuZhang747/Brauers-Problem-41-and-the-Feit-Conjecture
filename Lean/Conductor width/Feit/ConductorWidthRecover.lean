import Feit.ConductorWidthTraceAssembly

/-! # Recovery using one designated value and Fourier-selected values

The threshold proof keeps a value whose stabilizer is small, then selects
further values using characters that separate the remaining local automorphisms.
The separation premise below concerns literal automorphisms of the original
character field, rather than a conductor-recovery conclusion.
-/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

theorem exists_tuple_starting_with_value (g : G) {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        σ (ConductorWidthGalois.value χ g) = ConductorWidthGalois.value χ g →
        (∀ i, η i σ = 1) → σ = 1) :
    ∃ v : Fin (n + 1) → G, v 0 = g ∧ RecoversConductor χ.character v := by
  classical
  choose w hw using fun i => exists_value_stabilizer_le_kernel χ (η i)
  let v : Fin (n + 1) → G := Fin.cases g w
  refine ⟨v, rfl, ?_⟩
  have hF := χ.hasCyclotomicConductor
  have hT := hF.of_le (tupleField_le χ.character v)
  apply eq_of_dvd_of_full_prime_powers (conductor_pos hF)
    (conductor_dvd_of_field_le (tupleField_le χ.character v) hF)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpc := Nat.dvd_of_mem_primeFactors hp
  obtain hbot | ⟨σ, hσ, hne⟩ := (localGroup χ.field p).bot_or_exists_ne_one
  · exact False.elim (localGroup_ne_bot hF hp' hpc hbot)
  have hm : ∃ i : Fin (n + 1), σ (ConductorWidthGalois.value χ (v i)) ≠
      ConductorWidthGalois.value χ (v i) := by
    by_cases hg : σ (ConductorWidthGalois.value χ g) = ConductorWidthGalois.value χ g
    · have hex : ∃ i, η i σ ≠ 1 := by
        by_contra h
        apply hne
        apply hsep p hp σ hσ hg
        simpa only [not_exists, not_not] using h
      obtain ⟨i, hi⟩ := hex
      refine ⟨i.succ, ?_⟩
      change σ (ConductorWidthGalois.value χ (w i)) ≠ ConductorWidthGalois.value χ (w i)
      exact fun he => hi (hw i σ he)
    · exact ⟨0, hg⟩
  obtain ⟨i, hi⟩ := hm
  have hfull := (value_full_prime_power_iff_moved hF
    (ConductorWidthGalois.value χ (v i)) hp' hpc).mpr ⟨σ, hσ, hi⟩
  exact hfull.trans (conductor_dvd_of_field_le
    (valueField_le_tupleField χ.character v i) hT)

theorem width_le_one_add_of_separates (g : G) {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        σ (ConductorWidthGalois.value χ g) = ConductorWidthGalois.value χ g →
        (∀ i, η i σ = 1) → σ = 1) : width χ.character ≤ n + 1 := by
  obtain ⟨v, _, hv⟩ := exists_tuple_starting_with_value χ g η hsep
  exact width_le_of_recovers χ.character v hv

end Feit.ConductorWidthTrace
