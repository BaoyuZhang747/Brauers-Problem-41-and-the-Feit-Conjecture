import Feit.Conductor
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Conductors of products from distinct prime cyclotomic fields

The lower constructions need this for products of their actual Gauss sums.
Each factor belongs to its prime cyclotomic field and is not rational.
Cyclotomic intersection and division recover each prime from the conductor
of the product. No quadratic discriminant or literature input is required.
-/

noncomputable section

namespace Feit.ConductorWidthProductConductor

theorem cyclotomic_one : cyclotomicField 1 = (⊥ : IntermediateField ℚ ℂ) := by
  apply le_antisymm ?_ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  have hz1 : z = 1 := by simpa using hz
  rw [hz1]
  exact one_mem _

private theorem pairwise_prod_dvd {ι : Type*} (s : Finset ι) (p : ι → ℕ) (c : ℕ) :
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (p i) (p j)) →
    (∀ i ∈ s, p i ∣ c) → (∏ i ∈ s, p i) ∣ c := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
      intro hpair hd
      rw [Finset.prod_insert ha]
      have hcop : Nat.Coprime (p a) (∏ i ∈ s, p i) :=
        Nat.coprime_prod_right_iff.mpr fun j hj =>
          hpair a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
            (fun he => ha (he.symm ▸ hj))
      apply hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self _ _))
      exact ih
        (fun i hi j hj hij => hpair i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hd i (Finset.mem_insert_of_mem hi))

/-- Exact conductor of a product of nonrational elements belonging to
distinct prime cyclotomic fields. The empty support has conductor one. -/
theorem conductor_adjoin_product {ι : Type*} (s : Finset ι)
    (p : ι → ℕ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, (p i).Prime)
    (hinj : Set.InjOn p (↑s : Set ι))
    (hmem : ∀ i ∈ s, z i ∈ cyclotomicField (p i))
    (hirr : ∀ i ∈ s, z i ∉ (⊥ : IntermediateField ℚ ℂ)) :
    conductor (IntermediateField.adjoin ℚ {∏ i ∈ s, z i}) = ∏ i ∈ s, p i := by
  classical
  let m := ∏ i ∈ s, p i
  let F : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {∏ i ∈ s, z i}
  have hm : 0 < m := Finset.prod_pos fun i hi => (hp i hi).pos
  have hprodmem : (∏ i ∈ s, z i) ∈ cyclotomicField m := by
    apply (cyclotomicField m).prod_mem
    intro i hi
    exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p hi) (hmem i hi)
  have hF : F ≤ cyclotomicField m := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hprodmem
  have hc : HasCyclotomicConductor F := ⟨m, hm, hF⟩
  have hcd : conductor F ∣ m := conductor_dvd_cyclotomic_index hm hF
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (p i) (p j) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hp i hi) (hp j hj)).mpr (fun h => hij (hinj hi hj h))
  have hdiv : ∀ i ∈ s, p i ∣ conductor F := by
    intro i hi
    by_contra hpi
    let r := ∏ j ∈ s.erase i, p j
    have hr : 0 < r := Finset.prod_pos fun j hj => (hp j (Finset.mem_of_mem_erase hj)).pos
    have hmEq : m = p i * r := (Finset.mul_prod_erase s p hi).symm
    have hcirr : Nat.Coprime (conductor F) (p i) :=
      ((hp i hi).coprime_iff_not_dvd.mpr hpi).symm
    have hcdr : conductor F ∣ r :=
      hcirr.dvd_of_dvd_mul_left (by simpa only [hmEq] using hcd)
    have htotal : (∏ j ∈ s, z j) ∈ cyclotomicField r := by
      apply cyclotomicField_le_of_dvd hcdr
      apply le_cyclotomicField_conductor hc
      exact IntermediateField.subset_adjoin ℚ {∏ j ∈ s, z j} (Set.mem_singleton _)
    have hother : (∏ j ∈ s.erase i, z j) ∈ cyclotomicField r := by
      apply (cyclotomicField r).prod_mem
      intro j hj
      exact cyclotomicField_le_of_dvd (Finset.dvd_prod_of_mem p hj)
        (hmem j (Finset.mem_of_mem_erase hj))
    have hne : (∏ j ∈ s.erase i, z j) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj hz
      apply hirr j (Finset.mem_of_mem_erase hj)
      rw [hz]
      exact (⊥ : IntermediateField ℚ ℂ).zero_mem
    have heq : (∏ j ∈ s, z j) / (∏ j ∈ s.erase i, z j) = z i := by
      rw [← Finset.mul_prod_erase s z hi]
      exact mul_div_cancel_right₀ _ hne
    have hzi : z i ∈ cyclotomicField r := heq ▸ (cyclotomicField r).div_mem htotal hother
    have hcop : Nat.Coprime (p i) r := by
      apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      exact hpair i hi j (Finset.mem_of_mem_erase hj)
        (fun h => (Finset.ne_of_mem_erase hj) h.symm)
    have hboth : z i ∈ cyclotomicField (p i) ⊓ cyclotomicField r := ⟨hmem i hi, hzi⟩
    rw [cyclotomicField_inf (hp i hi).pos hr, hcop.gcd_eq_one, cyclotomic_one] at hboth
    exact hirr i hi hboth
  exact Nat.dvd_antisymm hcd (pairwise_prod_dvd s p (conductor F) hpair hdiv)

end Feit.ConductorWidthProductConductor
