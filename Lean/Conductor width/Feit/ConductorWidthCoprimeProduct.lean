import Feit.Conductor
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Conductors of products with coprime factor conductors

Each nonzero factor can be recovered by dividing the full product by the
remaining factors. Its conductor consequently divides the lcm of the full
product conductor and the remaining indices. Coprimality removes those
remaining indices. This applies to prime powers as well as primes, and
requires no premise about the conductor of the full product.
-/

noncomputable section

namespace Feit.ConductorWidthCoprimeProduct

/-- A finite product of nonzero elements with pairwise coprime cyclotomic
conductors has conductor equal to the product of the factor conductors.
The empty product is included. -/
theorem conductor_adjoin_product {ι : Type*} (s : Finset ι)
    (m : ι → ℕ) (z : ι → ℂ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j))
    (hmem : ∀ i ∈ s, z i ∈ cyclotomicField (m i))
    (hcond : ∀ i ∈ s, conductor (IntermediateField.adjoin ℚ {z i}) = m i)
    (hne : ∀ i ∈ s, z i ≠ 0) :
    conductor (IntermediateField.adjoin ℚ {∏ i ∈ s, z i}) = ∏ i ∈ s, m i := by
  classical
  let M := ∏ i ∈ s, m i
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {∏ i ∈ s, z i}
  have hM : 0 < M := Finset.prod_pos hm
  have hprodmem : (∏ i ∈ s, z i) ∈ cyclotomicField M := by
    apply (cyclotomicField M).prod_mem
    intro i hi
    exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem m hi) (hmem i hi)
  have hF : F ≤ cyclotomicField M := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hprodmem
  have hc : HasCyclotomicConductor F := ⟨M, hM, hF⟩
  have hcd : conductor F ∣ M := conductor_dvd_cyclotomic_index hM hF
  have hdiv : ∀ i ∈ s, m i ∣ conductor F := by
    intro i hi
    let r := ∏ j ∈ s.erase i, m j
    have hr : 0 < r := Finset.prod_pos fun j hj => hm j (Finset.mem_of_mem_erase hj)
    let N := Nat.lcm (conductor F) r
    have hN : 0 < N := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (conductor_pos hc).ne' hr.ne')
    have htotal : (∏ j ∈ s, z j) ∈ cyclotomicField N := by
      apply cyclotomicField_le_of_dvd (Nat.dvd_lcm_left (conductor F) r)
      apply le_cyclotomicField_conductor hc
      exact IntermediateField.subset_adjoin ℚ {∏ j ∈ s, z j} (Set.mem_singleton _)
    have hother : (∏ j ∈ s.erase i, z j) ∈ cyclotomicField r := by
      apply (cyclotomicField r).prod_mem
      intro j hj
      exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem m hj)
        (hmem j (Finset.mem_of_mem_erase hj))
    have hne' : (∏ j ∈ s.erase i, z j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hne j (Finset.mem_of_mem_erase hj)
    have heq : (∏ j ∈ s, z j) / (∏ j ∈ s.erase i, z j) = z i := by
      rw [← Finset.mul_prod_erase s z hi]
      exact mul_div_cancel_right₀ _ hne'
    have hzi : z i ∈ cyclotomicField N := heq ▸ (cyclotomicField N).div_mem htotal
      (cyclotomicField_le_of_dvd (Nat.dvd_lcm_right (conductor F) r) hother)
    have hziField : IntermediateField.adjoin ℚ {z i} ≤ cyclotomicField N := by
      apply IntermediateField.adjoin_le_iff.mpr
      intro x hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact hzi
    have hmi : m i ∣ N := by
      rw [← hcond i hi]
      exact conductor_dvd_cyclotomic_index hN hziField
    have hcop : Nat.Coprime (m i) r := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hpair i hi j (Finset.mem_of_mem_erase hj)
        (fun h => (Finset.ne_of_mem_erase hj) h.symm)
    exact hcop.dvd_of_dvd_mul_right (hmi.trans (Nat.lcm_dvd_mul (conductor F) r))
  apply Nat.dvd_antisymm hcd
  apply Finset.prod_dvd_of_isRelPrime ?_ hdiv
  intro i hi j hj hij
  exact Nat.coprime_iff_isRelPrime.mp (hpair i hi j hj hij)

end Feit.ConductorWidthCoprimeProduct
