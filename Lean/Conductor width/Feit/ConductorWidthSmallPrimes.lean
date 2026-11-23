import Feit.ConductorWidthMinimum
import Feit.ConductorWidthLocalOrder
import Feit.ConductorWidthFieldsCyclic
import Feit.ConductorWidthFieldSingle

/-! The one-value consequences mentioned in the historical comparison.
These are deductions from the unconditional bounds and local cyclotomic
kernel results. No historical character-theoretic theorem is an input. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

theorem width_le_one_of_at_most_two_primes
    (ht : (characterConductor χ.character).primeFactors.card ≤ 2) :
    width χ.character ≤ 1 := by
  by_contra! hw
  have hp := prime_count_of_width_gt χ hw
  norm_num at hp
  omega

/-- The hypothesis concerns an odd repeated prime, not oddness of the
whole conductor; in particular this also covers even total conductors. -/
theorem width_le_one_of_three_primes_and_odd_square
    (ht : (characterConductor χ.character).primeFactors.card ≤ 3)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hsq : p ^ 2 ∣ characterConductor χ.character) :
    width χ.character ≤ 1 := by
  have hw2 : width χ.character ≤ 2 := by
    by_contra! hw
    have h := prime_count_of_width_gt χ hw
    norm_num at h
    omega
  by_contra! hw
  have he : width χ.character = 2 := by omega
  have hmul : p * p ∣ characterConductor χ.character := by simpa [pow_two] using hsq
  have hpc : p ∣ characterConductor χ.character := (dvd_mul_right p p).trans hmul
  have hpp : p ∣ characterConductor χ.character / p :=
    (Nat.dvd_div_iff_mul_dvd hpc).mpr hmul
  have hmem := hp.mem_primeFactors hpc
    (conductor_pos χ.hasCyclotomicConductor).ne'
  have htwo := actual_local_card_two χ (by decide : 2 ≤ 2)
    (show (characterConductor χ.character).primeFactors.card ≤ 2 ^ 2 - 1 by
      norm_num; exact ht) he hmem
  have hcard := localGroup_card_of_dvd_div χ.hasCyclotomicConductor hp hpc hpp
  have hp2 : p = 2 := hcard.symm.trans htwo
  exact hodd.ne_two_of_dvd_nat (dvd_refl p) hp2

/-- Width at most one supplies an actual value even when the width is zero. -/
theorem exists_single_value_of_width_le_one (hw : width χ.character ≤ 1) :
    ∃ g : G, conductor (valueField χ.character g) = characterConductor χ.character := by
  have hz : width χ.character = 0 ∨ width χ.character = 1 := by omega
  rcases hz with hz | hz
  · obtain ⟨u, hu⟩ := width_attained χ.character
    have hc : characterConductor χ.character = 1 := by
      have he : conductor (tupleField χ.character u) = characterConductor χ.character := hu
      have hf : tupleField χ.character u = ⊥ := by
        apply le_antisymm _ bot_le
        apply characterField_le_iff.mpr
        intro i
        exact False.elim (by have := i.isLt; omega)
      rw [hf, conductor_bot] at he
      exact he.symm
    refine ⟨1, ?_⟩
    have hf : valueField χ.character 1 = ⊥ := by
      apply le_antisymm _ bot_le
      apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      rw [χ.character_one]
      exact natCast_mem _ _
    rw [hf, conductor_bot, hc]
  · have ha := width_attained χ.character
    rw [hz] at ha
    obtain ⟨u, hu⟩ := ha
    refine ⟨u 0, ?_⟩
    have he : u = fun _ : Fin 1 => u 0 := by
      funext i
      congr 1
      exact Subsingleton.elim i 0
    have hf := (congrArg (tupleField χ.character) he).trans
      (tupleField_singleton χ.character (u 0))
    exact (congrArg conductor hf).symm.trans hu

theorem one_value_of_at_most_two_primes
    (ht : (characterConductor χ.character).primeFactors.card ≤ 2) :
    ∃ g : G, conductor (valueField χ.character g) = characterConductor χ.character :=
  exists_single_value_of_width_le_one χ (width_le_one_of_at_most_two_primes χ ht)

theorem one_value_of_three_primes_and_odd_square
    (ht : (characterConductor χ.character).primeFactors.card ≤ 3)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hsq : p ^ 2 ∣ characterConductor χ.character) :
    ∃ g : G, conductor (valueField χ.character g) = characterConductor χ.character :=
  exists_single_value_of_width_le_one χ
    (width_le_one_of_three_primes_and_odd_square χ ht hp hodd hsq)

end Feit.ConductorWidthTrace
