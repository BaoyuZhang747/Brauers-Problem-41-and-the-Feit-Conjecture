import Feit.E8CubicOriginalSupportModulusR51

/-! The residual on the SAME finite Galois group is represented on the
literal squarefree support modulus. The local characters and support are
those already selected by the original prime CRT, not a new residual. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalResidueCharacterR51
open E8CubicOriginalPrimeCRTR51 E8CubicOriginalSupportModulusR51
  FiniteCyclotomicExponentTests

theorem original_support_divides (n : ℕ) (s : Finset n.primeFactors) :
    (∏ p ∈ s, (p : ℕ)) ∣ n := by
  classical
  let t : Finset ℕ := s.image (fun p : n.primeFactors => (p : ℕ))
  have ht : t ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  have he : (∏ p ∈ s, (p : ℕ)) = ∏ p ∈ t, p := by
    rw [Finset.prod_image]
    intro p _ q _ hpq
    exact Subtype.val_injective hpq
  rw [he]
  exact (Finset.prod_dvd_prod_of_subset t n.primeFactors (fun p => p) ht).trans
    (Nat.prod_primeFactors_dvd n)

/-- Product of the SAME local characters on their literal residue maps. -/
def originalResidueCharacter (n : ℕ)
    (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
    (s : Finset n.primeFactors) :
    (ZMod (∏ p ∈ s, (p : ℕ)))ˣ →* cyclotomicClosureˣ where
  toFun u := ∏ p : s, bp p.val
    (ZMod.unitsMap (Finset.dvd_prod_of_mem (fun q : n.primeFactors => (q : ℕ))
      p.property) u)
  map_one' := by simp
  map_mul' u v := by simp only [map_mul, Finset.prod_mul_distrib]

theorem originalResidueCharacter_cube (n : ℕ)
    (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
    (s : Finset n.primeFactors) (hcube : ∀ p u, bp p u ^ 3 = 1)
    (u : (ZMod (∏ p ∈ s, (p : ℕ)))ˣ) :
    originalResidueCharacter n bp s u ^ 3 = 1 := by
  change (∏ p : s, bp p.val _) ^ 3 = 1
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one (fun p _ => hcube p.val _)

/-- No independent finite residual is chosen: its exponent reduction is
the product of the original CRT prime coordinates. -/
theorem original_finite_residue_factorization
    (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
    (bE : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup →*
      cyclotomicClosureˣ)
    (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
    (s : Finset n.primeFactors)
    (hprod : ∀ sigma, bE sigma = ∏ p ∈ s, bp p
      (ZMod.unitsMap (dvd_pow_self (p : ℕ)
        (Nat.succ_ne_zero (n.factorization p - 1)))
          ((originalPrimaryCRT a n hcop sigma).2 p)))
    (sigma : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup) :
    bE sigma = originalResidueCharacter n bp s
      (ZMod.unitsMap (dvd_mul_of_dvd_right (original_support_divides n s)
        (3 ^ (a + 1))) (exponentEquiv (3 ^ (a + 1) * n) sigma.val)) := by
  classical
  rw [hprod, ← Finset.prod_coe_sort]
  change (∏ p : s, bp p.val _) = ∏ p : s, bp p.val _
  apply Finset.prod_congr rfl
  intro p _
  rw [originalPrimaryCRT_reduction]
  congr 1
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]

end Feit.E8CubicOriginalResidueCharacterR51
