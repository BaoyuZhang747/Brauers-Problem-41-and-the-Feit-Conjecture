import Feit.CyclicNormCocycle
import Feit.CyclotomicKummerCocycle
import Mathlib.Data.Nat.ModEq

/-! The original two-prime phase is selected once from the two returns.
Primary support is deduced from the crossed law, the period modulo its
kernel and the actual complementary-root action. It is not a premise.
The two primitive ratio roots are arithmetic coordinates of the two
cyclotomic generators; no desired phase or common return is supplied. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7ToralTwoPrimePhaseR51

variable {Gamma C : Type*} [Group Gamma] [CommGroup C]
  (u : Gamma →* MulAut C) (a : Gamma → C)

theorem cocycle_power_fixed
    (ha : CyclicNormCocycle.IsCocycle u a) (tau : Gamma) (M : ℕ)
    (hfix : u tau (a tau ^ M) = a tau ^ M) (n : ℕ) :
    a (tau ^ n) ^ M = (a tau ^ M) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, CyclicNormCocycle.one_eq_one u a ha, one_pow]
  | succ n ih =>
    rw [pow_succ', ha, mul_pow, ← map_pow, ih, map_pow, hfix, pow_succ']

/-- A return along the M-primary generator has no complementary part.
The return itself need not be an ordinary homomorphism. -/
theorem primary_support
    (ha : CyclicNormCocycle.IsCocycle u a) (tau : Gamma)
    (M N : ℕ) (hcop : M.Coprime N)
    (hroot : a tau ^ (M * N) = 1)
    (hperiod : a (tau ^ M) = 1)
    (hfix : ∀ x : C, x ^ N = 1 → u tau x = x) :
    a tau ^ M = 1 := by
  have hN : (a tau ^ M) ^ N = 1 := by
    rw [← pow_mul]
    exact hroot
  have hM : (a tau ^ M) ^ M = 1 := by
    rw [← cocycle_power_fixed u a ha tau M (hfix _ hN) M, hperiod, one_pow]
  exact (pow_eq_one_iff_of_coprime hcop).mp ⟨hM, hN⟩

/-- CRT chooses a single exponent for both primary returns, before any
later coefficient automorphism or lower carrier is selected. -/
theorem exists_single_exponent
    {F : Type*} [Field F] (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hcop : M.Coprime N) (rM rN xM xN : F)
    (hrM : IsPrimitiveRoot rM M) (hrN : IsPrimitiveRoot rN N)
    (hxM : xM ^ M = 1) (hxN : xN ^ N = 1) :
    ∃ j : Fin (M * N), rM ^ j.val = xM ∧ rN ^ j.val = xN := by
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨jM, _, hjM⟩ := hrM.eq_pow_of_pow_eq_one hxM
  obtain ⟨jN, _, hjN⟩ := hrN.eq_pow_of_pow_eq_one hxN
  let j := Nat.chineseRemainder hcop jM jN
  refine ⟨⟨j.val % (M * N), Nat.mod_lt _ (Nat.mul_pos hM hN)⟩, ?_, ?_⟩
  · have hmod : j.val % (M * N) ≡ jM [MOD M] :=
      ((Nat.mod_modEq j.val (M * N)).of_dvd (dvd_mul_right M N)).trans j.property.1
    exact (pow_eq_pow_of_modEq hmod hrM.pow_eq_one).trans hjM
  · have hmod : j.val % (M * N) ≡ jN [MOD N] :=
      ((Nat.mod_modEq j.val (M * N)).of_dvd (dvd_mul_left N M)).trans j.property.2
    exact (pow_eq_pow_of_modEq hmod hrN.pow_eq_one).trans hjN

/-- The actual two crossed returns determine one root power. -/
theorem original_two_prime_phase
    (ha : CyclicNormCocycle.IsCocycle u a)
    (tauM tauN : Gamma) (M N : ℕ) (hM : 0 < M) (hN : 0 < N)
    (hcop : M.Coprime N)
    (hrootM : a tauM ^ (M * N) = 1)
    (hrootN : a tauN ^ (M * N) = 1)
    (hperiodM : a (tauM ^ M) = 1) (hperiodN : a (tauN ^ N) = 1)
    (hfixM : ∀ x : C, x ^ N = 1 → u tauM x = x)
    (hfixN : ∀ x : C, x ^ M = 1 → u tauN x = x)
    (embed : C →* cyclotomicClosureˣ)
    (rM rN : cyclotomicClosure)
    (hrM : IsPrimitiveRoot rM M) (hrN : IsPrimitiveRoot rN N) :
    ∃ j : Fin (M * N),
      rM ^ j.val = (embed (a tauM) : cyclotomicClosure) ∧
      rN ^ j.val = (embed (a tauN) : cyclotomicClosure) := by
  have hMreturn := primary_support u a ha tauM M N hcop hrootM hperiodM hfixM
  have hNroot : a tauN ^ (N * M) = 1 := by simpa only [Nat.mul_comm] using hrootN
  have hNreturn := primary_support u a ha tauN N M hcop.symm hNroot hperiodN hfixN
  apply exists_single_exponent M N hM hN hcop rM rN
    (embed (a tauM) : cyclotomicClosure) (embed (a tauN) : cyclotomicClosure) hrM hrN
  · simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun x : C => (embed x : cyclotomicClosure)) hMreturn
  · simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun x : C => (embed x : cyclotomicClosure)) hNreturn

end Feit.E7ToralTwoPrimePhaseR51
