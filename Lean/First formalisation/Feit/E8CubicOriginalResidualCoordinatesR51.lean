import Feit.E8CubicOriginalResidualConductorR51
import Feit.E8CubicOriginalResidueCharacterR51

/-! One original prime-CRT selection supplies BOTH the least residual
modulus and its actual residue-unit character. This joins the already
proved root-modulus and local-witness consumers with the exact finite
factorization, so the conductor and residue character cannot drift. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalResidualCoordinatesR51
open E8CubicOriginalPrimeCRTR51 E8CubicOriginalRelativeCRTR51
  E8CubicOriginalSupportModulusR51 E8CubicOriginalSupportWitnessR51
  E8CubicOriginalLeastConductorR51 E8CubicOriginalFiniteLocalConsequencesR51
  CyclicNormGaloisRestriction E8CubicOriginalResidueCharacterR51
  FiniteCyclotomicExponentTests

theorem exists_original_residual_coordinates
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
    ∃ (m₀ : ℕ) (hm : m₀ ∣ n) (bm : (ZMod m₀)ˣ →* cyclotomicClosureˣ),
      (∀ u, bm u ^ 3 = 1) ∧
      (1 < m₀ → bm ≠ 1) ∧
      (∀ sigma, bE sigma = bm
        (ZMod.unitsMap (dvd_mul_of_dvd_right hm (3 ^ (a + 1)))
          (exponentEquiv (3 ^ (a + 1) * n) sigma.val))) ∧
      Squarefree m₀ ∧
      IsLeast {d : ℕ | RootModulus (cyclotomicField 3)
        (cyclotomicField_le_closure (by decide : 0 < 3)) b d} m₀ ∧
      (∀ ell : ℕ, ell.Prime → ell ∣ m₀ → 3 ∣ ell - 1) ∧
      ∀ ell : ℕ, ell.Prime → ell ∣ m₀ → ∀ d : ℕ, ell.Coprime d →
        ∃ tau : (IntermediateField.restrict
            (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
          (∀ z : cyclotomicClosure, z ^ d = 1 → tau.val z = z) ∧ b tau ≠ 1 := by
  classical
  obtain ⟨bp, s, hpcube, hs, hprime, hsq, hprod⟩ :=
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
  have hleast := original_support_isLeast_finite (cyclotomicField 3)
    (cyclotomicField_le_closure (by decide : 0 < 3)) b m₀ hsq
    (original_support_root_modulus a n hcop bE b hfactor bp s hprod) hlocal
  have hfinite := original_finite_residue_factorization a n hcop bE bp s hprod
  refine ⟨m₀, original_support_divides n s, originalResidueCharacter n bp s,
    originalResidueCharacter_cube n bp s hpcube, ?_, hfinite,
    hsq, hleast, ?_, hlocal⟩
  · intro hlarge htrivial
    have hb : ∀ sigma, b sigma = 1 := by
      intro sigma
      rw [← DFunLike.congr_fun hfactor sigma]
      change bE _ = 1
      rw [hfinite, htrivial]
      rfl
    have hone : RootModulus (cyclotomicField 3)
        (cyclotomicField_le_closure (by decide : 0 < 3)) b 1 :=
      ⟨by decide, fun sigma _ => hb sigma⟩
    exact (Nat.not_le_of_gt hlarge) (hleast.2 hone)
  · intro ell hell held
    obtain ⟨p, hps, help⟩ :=
      (hell.prime.dvd_finsetProd_iff (fun p : n.primeFactors => (p : ℕ))).mp held
    have he : ell = (p : ℕ) :=
      (Nat.prime_dvd_prime_iff_eq hell (Nat.prime_of_mem_primeFactors p.property)).mp help
    simpa only [he] using hprime p hps

end Feit.E8CubicOriginalResidualCoordinatesR51
