import Feit.E8CubicOriginalSupportWitnessR51

/-! The SAME finite residual determines an internally selected squarefree
least relative root modulus. The selected local witnesses are actual
closure automorphisms, fixing each specified finite coprime root order.
This is the residual b's conductor; the alpha-dependent full coset
conductor is a separate subsequent deduction. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalResidualConductorR51
open E8CubicOriginalPrimeCRTR51 E8CubicOriginalRelativeCRTR51
  E8CubicOriginalSupportModulusR51 E8CubicOriginalSupportWitnessR51
  E8CubicOriginalLeastConductorR51 E8CubicOriginalFiniteLocalConsequencesR51
  CyclicNormGaloisRestriction

theorem exists_original_residual_conductor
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
    (hcube : ∀ sigma, bE sigma ^ 3 = 1)
    (hfour : bE (originalPureFiniteAutomorphism a n hcop) = 1) :
    ∃ m₀ : ℕ, Squarefree m₀ ∧
      IsLeast {d : ℕ | RootModulus (cyclotomicField 3)
        (cyclotomicField_le_closure (by decide : 0 < 3)) b d} m₀ ∧
      (∀ ell : ℕ, ell.Prime → ell ∣ m₀ → 3 ∣ ell - 1) ∧
      ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
        ∃ tau : (IntermediateField.restrict
            (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
          (∀ z : cyclotomicClosure, z ^ d = 1 → tau.val z = z) ∧ b tau ≠ 1 := by
  classical
  obtain ⟨bp, s, _hcube, hs, hprime, hsq, hprod⟩ :=
    exists_original_relative_squarefree_support a n hcop bE hcube hfour
  let m₀ := ∏ p ∈ s, (p : ℕ)
  have hlocal : ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
      ∃ tau : (IntermediateField.restrict
          (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
        (∀ z : cyclotomicClosure, z ^ d = 1 → tau.val z = z) ∧ b tau ≠ 1 := by
    intro ell hell held d hcopd
    obtain ⟨p, hps, help⟩ :=
      (hell.prime.dvd_finsetProd_iff (fun p : n.primeFactors => (p : ℕ))).mp held
    have he : ell = (p : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hell (Nat.prime_of_mem_primeFactors p.property)).mp help
    subst ell
    exact exists_original_supported_local_witness a n hcop bE b hfactor
      bp s hprod p hps ((hs p).mp hps) d hcopd
  refine ⟨m₀, hsq, ?_, ?_, hlocal⟩
  · exact original_support_isLeast_finite (cyclotomicField 3)
      (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀ hsq
      (original_support_root_modulus a n hcop bE b hfactor bp s hprod) hlocal
  · intro ell hell held
    obtain ⟨p, hps, help⟩ :=
      (hell.prime.dvd_finsetProd_iff (fun p : n.primeFactors => (p : ℕ))).mp held
    have he : ell = (p : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hell (Nat.prime_of_mem_primeFactors p.property)).mp help
    simpa only [he] using hprime p hps

end Feit.E8CubicOriginalResidualConductorR51
