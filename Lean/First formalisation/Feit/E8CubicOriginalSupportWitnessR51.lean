import Feit.E8CubicOriginalLocalSupportR51
import Feit.E8CubicOriginalFiniteLocalConsequencesR51

/-! Nontrivial local witnesses are constructed from the SAME residual's
actual prime factors. They depend only on a specified finite root order;
no globally pure-local Galois automorphism is used. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalSupportWitnessR51
open E8CubicOriginalLocalSupportR51 E8CubicOriginalSupportModulusR51
  E8CubicOriginalPrimeCRTR51 E8CubicOriginalRelativeUnitsR51
  FiniteCyclotomicExponentTests CyclicNormGaloisRestriction

theorem exists_original_supported_finite_action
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
    (p : n.primeFactors) (hps : p ∈ s) (hbp : bp p ≠ 1) :
    ∃ sigma : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup,
      ZMod.unitsMap (Nat.ordCompl_dvd (3 ^ (a + 1) * n) (p : ℕ))
        (exponentEquiv (3 ^ (a + 1) * n) sigma.val) = 1 ∧ bE sigma ≠ 1 := by
  classical
  have hp : Nat.Prime (p : ℕ) := Nat.prime_of_mem_primeFactors p.property
  have hpn : (p : ℕ) ∣ n := Nat.dvd_of_mem_primeFactors p.property
  have hp3 : (p : ℕ) ≠ 3 := by
    intro he
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hcop) (he ▸ hpn)
  obtain ⟨t, ht⟩ : ∃ t, bp p t ≠ 1 := by
    by_contra h
    apply hbp
    apply MonoidHom.ext
    intro t
    change bp p t = 1
    exact not_not.mp (fun ht => h ⟨t, ht⟩)
  let m := 3 ^ (a + 1) * n
  have hpm : (p : ℕ) ∣ m := dvd_mul_of_dvd_right hpn _
  obtain ⟨u, hup, huc⟩ := exists_original_pure_prime_unit m p hp hpm t
  have h3m : 3 ∣ m := dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n
  have h3c : 3 ∣ ordCompl[(p : ℕ)] m := Nat.dvd_ordCompl_of_dvd_not_dvd h3m
    (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  have hu3 : ZMod.unitsMap h3m u = 1 := by
    have he := congrArg (ZMod.unitsMap h3c) huc
    simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] using he
  let sigma : (IntermediateField.restrict (cyclotomicField_le_of_dvd h3m)).fixingSubgroup :=
    ⟨automorphism m u, (original_relative_exponent_iff m h3m _).mpr (by
      rw [show exponentEquiv m (automorphism m u) = u from
        (exponentEquiv m).apply_symm_apply u]
      exact hu3)⟩
  have hsigma : exponentEquiv m sigma.val = u := (exponentEquiv m).apply_symm_apply u
  have hvalue : bE sigma = bp p t := by
    rw [hprod]
    have hother (q : n.primeFactors) (_ : q ∈ s) (hqp : q ≠ p) :
        bp q (ZMod.unitsMap (dvd_pow_self (q : ℕ)
          (Nat.succ_ne_zero (n.factorization q - 1)))
            ((originalPrimaryCRT a n hcop sigma).2 q)) = 1 := by
      rw [originalPrimaryCRT_reduction, hsigma]
      have hqm : (q : ℕ) ∣ m := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors q.property) _
      have hqc : (q : ℕ) ∣ ordCompl[(p : ℕ)] m :=
        Nat.dvd_ordCompl_of_dvd_not_dvd hqm (by
          intro hd
          have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors q.property)).mp hd
          exact hqp (Subtype.ext he.symm))
      have huq : ZMod.unitsMap hqm u = 1 := by
        have he := congrArg (ZMod.unitsMap hqc) huc
        simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] using he
      rw [huq, map_one]
    rw [Finset.prod_eq_single_of_mem p hps hother, originalPrimaryCRT_reduction,
      hsigma, hup]
  exact ⟨sigma, by rw [hsigma]; exact huc, by rw [hvalue]; exact ht⟩

/-- Each supported prime has a nontrivial lift in the SAME global fixing
group, simultaneously fixing the roots of every specified coprime order. -/
theorem exists_original_supported_local_witness
    (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
    (bE : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup →*
      cyclotomicClosureˣ)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : bE.comp (restriction (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))) = b)
    (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
    (s : Finset n.primeFactors)
    (hprod : ∀ sigma, bE sigma = ∏ p ∈ s, bp p
      (ZMod.unitsMap (dvd_pow_self (p : ℕ)
        (Nat.succ_ne_zero (n.factorization p - 1)))
          ((originalPrimaryCRT a n hcop sigma).2 p)))
    (p : n.primeFactors) (hps : p ∈ s) (hbp : bp p ≠ 1)
    (d : ℕ) (hpd : (p : ℕ).Coprime d) :
    ∃ tau : (IntermediateField.restrict
        (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
      (∀ z : cyclotomicClosure, z ^ d = 1 → tau.val z = z) ∧ b tau ≠ 1 := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hd : 0 < d := Nat.pos_of_ne_zero (by
    intro he
    have hone : (p : ℕ) = 1 := by simpa only [he, Nat.coprime_zero_right] using hpd
    exact hp.ne_one hone)
  obtain ⟨sigma, hu, hne⟩ :=
    exists_original_supported_finite_action a n hcop bE bp s hprod p hps hbp
  obtain ⟨tau, hrestriction, hfix⟩ := exists_original_relative_local_lift
    (3 ^ (a + 1) * n) d p hd hp hpd (cyclotomicField 3)
    (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n)) sigma hu
  refine ⟨tau, hfix, ?_⟩
  have he := DFunLike.congr_fun hfactor tau
  change bE (restriction _ _ _ _ tau) = b tau at he
  rw [hrestriction] at he
  exact he ▸ hne

end Feit.E8CubicOriginalSupportWitnessR51
