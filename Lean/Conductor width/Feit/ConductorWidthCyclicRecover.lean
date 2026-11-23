import Feit.ConductorWidthRecover

/-! # Recovery from one cyclic restriction and Fourier-selected values -/
noncomputable section
namespace Feit.ConductorWidth

theorem power_valueField_le_cyclicValueField {G : Type*} [Group G]
    (f : G → ℂ) (g : G) (j : ℤ) :
    valueField f (g ^ j) ≤ cyclicValueField f g := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  rcases Set.mem_singleton_iff.mp hz with rfl
  exact mem_characterField (fun i : ℤ => f (g ^ i)) j

end Feit.ConductorWidth

namespace Feit.ConductorWidthTrace
open ConductorWidth
variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

theorem exists_cyclic_tuple_starting_with_value (g : G) {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        (∀ j : ℤ, σ (ConductorWidthGalois.value χ (g ^ j)) =
          ConductorWidthGalois.value χ (g ^ j)) →
        (∀ i, η i σ = 1) → σ = 1) :
    ∃ v : Fin (n + 1) → G, v 0 = g ∧
      conductor (cyclicTupleField χ.character v) = characterConductor χ.character := by
  classical
  choose w hw using fun i => exists_value_stabilizer_le_kernel χ (η i)
  let v : Fin (n + 1) → G := Fin.cases g w
  refine ⟨v, rfl, ?_⟩
  have hF := χ.hasCyclotomicConductor
  have hT := hF.of_le (cyclicTupleField_le χ.character v)
  apply eq_of_dvd_of_full_prime_powers (conductor_pos hF)
    (conductor_dvd_of_field_le (cyclicTupleField_le χ.character v) hF)
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpc := Nat.dvd_of_mem_primeFactors hp
  obtain hbot | ⟨σ, hσ, hne⟩ := (localGroup χ.field p).bot_or_exists_ne_one
  · exact False.elim (localGroup_ne_bot hF hp' hpc hbot)
  have hm : ∃ i : Fin (n + 1), ∃ j : ℤ,
      σ (ConductorWidthGalois.value χ (v i ^ j)) ≠
        ConductorWidthGalois.value χ (v i ^ j) := by
    by_cases hg : ∀ j : ℤ, σ (ConductorWidthGalois.value χ (g ^ j)) =
        ConductorWidthGalois.value χ (g ^ j)
    · have hex : ∃ i, η i σ ≠ 1 := by
        by_contra h
        apply hne
        apply hsep p hp σ hσ hg
        simpa only [not_exists, not_not] using h
      obtain ⟨i, hi⟩ := hex
      refine ⟨i.succ, 1, ?_⟩
      change σ (ConductorWidthGalois.value χ (w i ^ (1 : ℤ))) ≠
        ConductorWidthGalois.value χ (w i ^ (1 : ℤ))
      simpa only [zpow_one] using (fun he => hi (hw i σ he))
    · obtain ⟨j, hj⟩ := not_forall.mp hg
      exact ⟨0, j, hj⟩
  obtain ⟨i, j, hij⟩ := hm
  have hfull := (value_full_prime_power_iff_moved hF
    (ConductorWidthGalois.value χ (v i ^ j)) hp' hpc).mpr ⟨σ, hσ, hij⟩
  have hle : valueField χ.character (v i ^ j) ≤ cyclicTupleField χ.character v :=
    (power_valueField_le_cyclicValueField χ.character (v i) j).trans
      (le_iSup (fun a => cyclicValueField χ.character (v a)) i)
  exact hfull.trans (conductor_dvd_of_field_le hle hT)

theorem cyclicWidth_le_one_add_of_separates (g : G) {n : ℕ}
    (η : Fin n → ((χ.field ≃ₐ[ℚ] χ.field) →* ℂˣ))
    (hsep : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∀ σ ∈ localGroup χ.field p,
        (∀ j : ℤ, σ (ConductorWidthGalois.value χ (g ^ j)) =
          ConductorWidthGalois.value χ (g ^ j)) →
        (∀ i, η i σ = 1) → σ = 1) : cyclicWidth χ.character ≤ n + 1 := by
  obtain ⟨v, _, hv⟩ := exists_cyclic_tuple_starting_with_value χ g η hsep
  exact Nat.sInf_le ⟨v, hv⟩

end Feit.ConductorWidthTrace
