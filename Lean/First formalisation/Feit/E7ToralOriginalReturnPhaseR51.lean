import Feit.E7ToralTwoPrimePhaseR51
import Feit.CyclicNormTwoGeneratorMatchingR51

/-! The two-prime phase for the SAME prescribed original upper extension.
Pure cyclotomic coordinates refer to two actual automorphisms and one root.
The return support, single CRT phase and full crossed-return equality are
deduced. No phase or lower carrier has been selected in the input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7ToralOriginalReturnPhaseR51

variable {Q : Type*} [Group Q] [Finite Q]

def closureEvaluation (g : Q) : (Q →* ℂˣ) →* cyclotomicClosureˣ where
  toFun l := LinearCharacterGalois.closure l g
  map_one' := by apply Units.ext; apply Subtype.ext; simp
  map_mul' l k := by apply Units.ext; apply Subtype.ext; simp

theorem coefficient_fixed_of_root_fixed
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : ℕ)
    (hfix : ∀ x : cyclotomicClosure, x ^ n = 1 → sigma x = x)
    (l : Q →* ℂˣ) (hl : l ^ n = 1) :
    LinearCharacterGalois.coefficient sigma l = l := by
  ext q
  rw [LinearCharacterGalois.coefficient_coe]
  have hroot : (LinearCharacterGalois.closure l q : cyclotomicClosure) ^ n = 1 := by
    apply Subtype.ext
    change (((LinearCharacterGalois.closure l q : cyclotomicClosure) : ℂ) ^ n) = 1
    have h := DFunLike.congr_fun hl q
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val,
      Units.val_one, LinearCharacterGalois.closure_coe] using congrArg Units.val h
  rw [hfix _ hroot, LinearCharacterGalois.closure_coe]

theorem ratio_power (z : cyclotomicClosureˣ)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : ℕ) :
    CyclotomicKummerCocycle.ratio (z ^ n) sigma =
      CyclotomicKummerCocycle.ratio z sigma ^ n := by
  apply Units.ext
  simp only [CyclotomicKummerCocycle.ratio_val, Units.val_pow_eq_pow_val,
    map_pow, div_pow]

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (K E : IntermediateField ℚ ℂ) [Normal ℚ E]
    (hKE : K ≤ E) (hE : E ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A) (phi : A)
    (hgenA : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N phi))

/-- One exponent is determined by X before all coefficient automorphisms,
and its Kummer line equals the actual return on the original quotient. -/
theorem exists_original_phase
    (M P m : ℕ) (hM : 0 < M) (hP : 0 < P) (hcop : M.Coprime P)
    (hcard : Nat.card (A ⧸ N) = (M * P) * m)
    (hX : X.val.field ≤ E)
    (hvalues : ∀ b : (N ⊔ Subgroup.zpowers (phi ^ (M * P)) : Subgroup A),
      X (b : A) ∈ K)
    (tauM tauP : (IntermediateField.restrict (hKE.trans hE)).fixingSubgroup)
    (hgen :
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tauM) ⊔
      Subgroup.zpowers (CyclicNormGaloisRestriction.restriction K E hKE hE tauP) = ⊤)
    (hperiodM : (CyclicNormGaloisRestriction.restriction K E hKE hE tauM) ^ M = 1)
    (hperiodP : (CyclicNormGaloisRestriction.restriction K E hKE hE tauP) ^ P = 1)
    (hfixM : ∀ x : cyclotomicClosure, x ^ P = 1 → tauM.val x = x)
    (hfixP : ∀ x : cyclotomicClosure, x ^ M = 1 → tauP.val x = x)
    (z : cyclotomicClosureˣ) (hzE : (z : ℂ) ∈ E)
    (hzbase : (((z : cyclotomicClosure) ^ (M * P)) : ℂ) ∈ K)
    (hrM : IsPrimitiveRoot
      (CyclotomicKummerCocycle.ratio z tauM.val : cyclotomicClosure) M)
    (hrP : IsPrimitiveRoot
      (CyclotomicKummerCocycle.ratio z tauP.val : cyclotomicClosure) P) :
    ∃ j : Fin (M * P), ∃ ht :
      (((z ^ j.val : cyclotomicClosureˣ) : cyclotomicClosure) ^ Nat.card (A ⧸ N) : ℂ) ∈ K,
      CyclicNormExtensionReturns.returnLine N theta X K (hKE.trans hE) htheta hA =
        CyclotomicKummerCocycle.line hgenA K (hKE.trans hE) (z ^ j.val) ht := by
  let a := CyclicNormExtensionReturns.returnLine N theta X K (hKE.trans hE) htheta hA
  let u := ExtensionGaloisCocycleAction.lineAction N K (hKE.trans hE)
  have ha : CyclicNormCocycle.IsCocycle u a :=
    CyclicNormExtensionReturns.returnLine_mul N theta X K (hKE.trans hE) htheta hA
  have hroot (tau) : a tau ^ (M * P) = 1 := by
    apply (MonoidHom.eq_iff_eq_on_generator hgenA _ _).mpr
    exact CyclicNormExtensionReturns.returnLine_generator_pow N theta X K
      (hKE.trans hE) htheta hA
      (N ⊔ Subgroup.zpowers (phi ^ (M * P))) le_sup_left hvalues phi (M * P)
      ((show Subgroup.zpowers (phi ^ (M * P)) ≤
        N ⊔ Subgroup.zpowers (phi ^ (M * P)) from le_sup_right)
        (Subgroup.mem_zpowers _)) tau
  have hperiod (tau) (n : ℕ)
      (hn : (CyclicNormGaloisRestriction.restriction K E hKE hE tau) ^ n = 1) :
      a (tau ^ n) = 1 := by
    have he : CyclicNormGaloisRestriction.restriction K E hKE hE (tau ^ n) = 1 := by
      rw [map_pow, hn]
    have hfix := (CyclicNormGaloisRestriction.restriction_eq_one_iff K E hKE hE _).mp he
    exact CyclicNormExtensionReturns.returnLine_eq_one_of_fixed N theta X K
      (hKE.trans hE) htheta hA _ (fun x hx => hfix x (hX hx))
  obtain ⟨j, hjM, hjP⟩ := E7ToralTwoPrimePhaseR51.original_two_prime_phase
    u a ha tauM tauP M P hM hP hcop (hroot tauM) (hroot tauP)
    (hperiod tauM M hperiodM) (hperiod tauP P hperiodP)
    (fun l hl => coefficient_fixed_of_root_fixed tauM.val P hfixM l hl)
    (fun l hl => coefficient_fixed_of_root_fixed tauP.val M hfixP l hl)
    (closureEvaluation (QuotientGroup.mk' N phi)) _ _ hrM hrP
  have ht : (((z ^ j.val : cyclotomicClosureˣ) : cyclotomicClosure) ^
      Nat.card (A ⧸ N) : ℂ) ∈ K := by
    rw [hcard]
    have he : ((z : ℂ) ^ j.val) ^ ((M * P) * m) =
        ((z : ℂ) ^ (M * P)) ^ (j.val * m) := by
      simp only [← pow_mul]
      congr 1
      ring
    change ((z : ℂ) ^ j.val) ^ ((M * P) * m) ∈ K
    rw [he]
    exact K.pow_mem hzbase (j.val * m)
  refine ⟨j, ht, ?_⟩
  apply CyclicNormTwoGeneratorMatchingR51.returnLine_eq_kummer_two
    N theta X K E hKE hE htheta hA hgenA (z ^ j.val) ht hX
    (E.pow_mem hzE j.val) tauM tauP hgen
  · apply Units.ext
    change (a tauM (QuotientGroup.mk' N phi) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (z ^ j.val) tauM.val : cyclotomicClosure) : ℂ)
    rw [ratio_power]
    change (CyclotomicKummerCocycle.ratio z tauM.val : cyclotomicClosure) ^ j.val =
      (LinearCharacterGalois.closure (a tauM) (QuotientGroup.mk' N phi) : cyclotomicClosure) at hjM
    have he := congrArg (fun x : cyclotomicClosure => (x : ℂ)) hjM
    rw [LinearCharacterGalois.closure_coe] at he
    exact he.symm
  · apply Units.ext
    change (a tauP (QuotientGroup.mk' N phi) : ℂ) =
      ((CyclotomicKummerCocycle.ratio (z ^ j.val) tauP.val : cyclotomicClosure) : ℂ)
    rw [ratio_power]
    change (CyclotomicKummerCocycle.ratio z tauP.val : cyclotomicClosure) ^ j.val =
      (LinearCharacterGalois.closure (a tauP) (QuotientGroup.mk' N phi) : cyclotomicClosure) at hjP
    have he := congrArg (fun x : cyclotomicClosure => (x : ℂ)) hjP
    rw [LinearCharacterGalois.closure_coe] at he
    exact he.symm

end Feit.E7ToralOriginalReturnPhaseR51
