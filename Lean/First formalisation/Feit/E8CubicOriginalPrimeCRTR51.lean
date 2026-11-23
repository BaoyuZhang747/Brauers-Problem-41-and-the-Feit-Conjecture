import Feit.E8CubicOriginalConductorSupportR51
import Feit.E8CubicOriginalRelativeCRTR51
import Feit.ScalarCocyclePrimaryCRT
import Mathlib.Algebra.Group.Pi.Units

/-! The prime-factor coordinates are constructed for the SAME finite
relative Galois group. Compose the original ternary/complement CRT with the
literal prime-power CRT of the complementary modulus; no arbitrary e or
chosen prime support is supplied to the final original caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalPrimeCRTR51
open E8CubicOriginalRelativeCRTR51 E8CubicTernaryUnitKernelR51
  E8CubicOriginalConductorSupportR51

/-- Actual residue-unit CRT, indexed by the distinct prime divisors of n. -/
def primeUnitCRT (n : ℕ) [NeZero n] :
    (ZMod n)ˣ ≃* ((p : n.primeFactors) →
      (ZMod ((p : ℕ) ^ (n.factorization p - 1 + 1)))ˣ) := by
  have hexp (p : n.primeFactors) : n.factorization p - 1 + 1 = n.factorization p := by
    apply Nat.sub_add_cancel
    exact (Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd
      (NeZero.ne n) (Nat.dvd_of_mem_primeFactors p.property)
  let e : (ZMod n)ˣ ≃* ((p : n.primeFactors) →
      (ZMod ((p : ℕ) ^ n.factorization p))ˣ) :=
    (Units.mapEquiv (ZMod.equivPi n (NeZero.ne n)).toMulEquiv).trans MulEquiv.piUnits
  exact e.trans (MulEquiv.piCongrRight (fun p =>
    Units.mapEquiv (ZMod.ringEquivCongr
      (congrArg (fun k => (p : ℕ) ^ k) (hexp p).symm)).toMulEquiv))

/-- These coordinates belong to the literal original finite fixing group. -/
def originalPrimaryCRT (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n) :
    (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup ≃*
      (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker ×
        ((p : n.primeFactors) → (ZMod ((p : ℕ) ^ (n.factorization p - 1 + 1)))ˣ) :=
  (originalRelativeCRTEquiv a n hcop).trans
    ((MulEquiv.refl _).prodCongr (primeUnitCRT n))

theorem originalPrimaryCRT_pure (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n) :
    originalPrimaryCRT a n hcop (originalPureFiniteAutomorphism a n hcop) =
      (⟨four a, four_reduces_to_one a⟩, 1) := by
  change ((MulEquiv.refl _).prodCongr (primeUnitCRT n))
    (originalRelativeCRTEquiv a n hcop (originalPureFiniteAutomorphism a n hcop)) = _
  rw [originalRelativeCRTEquiv_pure]
  change ((⟨four a, four_reduces_to_one a⟩ :
    (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker), primeUnitCRT n 1) = _
  rw [map_one]

/-- The squarefree support of the SAME original finite residual, now with
all relative prime-factor coordinates constructed internally. The phase
normalization must have used this same pure finite lift before b was chosen. -/
theorem exists_original_relative_squarefree_support
    (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
    (b : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup →*
      cyclotomicClosureˣ)
    (hcube : ∀ sigma, b sigma ^ 3 = 1)
    (hfour : b (originalPureFiniteAutomorphism a n hcop) = 1) :
    ∃ (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
        (s : Finset n.primeFactors),
      (∀ p u, bp p u ^ 3 = 1) ∧
      (∀ p, p ∈ s ↔ bp p ≠ 1) ∧
      (∀ p ∈ s, 3 ∣ (p : ℕ) - 1) ∧
      Squarefree (∏ p ∈ s, (p : ℕ)) ∧
      ∀ sigma, b sigma = ∏ p ∈ s, bp p
        (ZMod.unitsMap (dvd_pow_self (p : ℕ)
          (Nat.succ_ne_zero (n.factorization p - 1)))
          ((originalPrimaryCRT a n hcop sigma).2 p)) := by
  have hp (p : n.primeFactors) : Nat.Prime (p : ℕ) :=
    Nat.prime_of_mem_primeFactors p.property
  have hthree (p : n.primeFactors) : (p : ℕ) ≠ 3 := by
    intro he
    have hd : 3 ∣ n := he ▸ Nat.dvd_of_mem_primeFactors p.property
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hcop) hd
  have hpure : (originalPrimaryCRT a n hcop).symm
      (⟨four a, four_reduces_to_one a⟩, 1) = originalPureFiniteAutomorphism a n hcop := by
    apply (originalPrimaryCRT a n hcop).injective
    rw [MulEquiv.apply_symm_apply, originalPrimaryCRT_pure]
  exact exists_original_squarefree_support a
    (fun p : n.primeFactors => (p : ℕ)) (fun p => n.factorization p - 1)
    Subtype.val_injective hp hthree (originalPrimaryCRT a n hcop) b hcube
    (by rw [hpure]; exact hfour)

end Feit.E8CubicOriginalPrimeCRTR51
