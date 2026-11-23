import Feit.ScalarTorusNormDescentR3
import Feit.FiniteTorusNormTowerR3

/-! Norms and exact character descent at arbitrary positive divisor
levels of the actual split and unitary scalar tori. -/

noncomputable section
namespace Feit.ScalarTorusNormDivisorsR3
open FiniteTorusNormR3 FiniteTorusNormTowerR3 FiniteTorusCharacterFourierR3
open ScalarTorusNormR3 ScalarTorusNormDescentR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3

section General
variable {T : Type*} [CommGroup T]

def normTo (φ : MulAut T) (m d : ℕ) (hd : d ∣ m) :
    fixedTorus φ m →* fixedTorus φ d :=
  (norm φ d (m/d)).comp
    (fixedTorusCongr φ (Nat.mul_div_cancel' hd).symm).toMonoidHom

theorem normTo_mul (φ : MulAut T) (d s : ℕ) (hd : 0 < d) :
    normTo φ (d*s) d (dvd_mul_right d s) = norm φ d s := by
  ext x
  change normProduct (φ ^ d) ((d*s)/d) x.val = normProduct (φ ^ d) s x.val
  rw [Nat.mul_div_cancel_left s hd]

theorem normTo_frobenius (φ : MulAut T) (m d : ℕ) (hd : d ∣ m)
    (x : fixedTorus φ m) :
    normTo φ m d hd (torusAutomorphism φ m x) =
      torusAutomorphism φ d (normTo φ m d hd x) := by
  apply Subtype.ext
  exact normProduct_commute (φ ^ d) φ ((Commute.refl φ).pow_left d) (m/d) x.val

variable {C : Type*} [CommGroup C]

def inflateTo (φ : MulAut T) (m d : ℕ) (hd : d ∣ m)
    (χ : fixedTorus φ d →* C) : fixedTorus φ m →* C :=
  χ.comp (normTo φ m d hd)

theorem inflateTo_mul (φ : MulAut T) (d s : ℕ) (hd : 0 < d)
    (χ : fixedTorus φ d →* C) :
    inflateTo φ (d*s) d (dvd_mul_right d s) χ = inflate φ d s χ := by
  unfold inflateTo inflate
  rw [normTo_mul φ d s hd]

end General

section Scalar
variable (L : Type*) [Field L] [IsAlgClosed L]

theorem normTo_surjective_of_power (φ : MulAut Lˣ) (Q : ℤ)
    (hφ : ∀ x, φ x = x ^ Q) (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) (hQneg : Q ^ d ≠ -1) :
    Function.Surjective (normTo φ m d hdiv) := by
  obtain ⟨s, rfl⟩ := hdiv
  rw [normTo_mul φ d s hd]
  exact norm_surjective_of_power L φ Q hφ d s hQneg (by nlinarith)

variable {C : Type*} [CommGroup C]

theorem existsUnique_inflateTo_of_fixed_of_power (φ : MulAut Lˣ) (Q : ℤ)
    (hφ : ∀ x, φ x = x ^ Q) (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) (hQ : Q ^ d ≠ 1) (hQneg : Q ^ d ≠ -1)
    (χ : fixedTorus φ m →* C)
    (hχ : χ.comp (torusAutomorphism φ m ^ d).toMonoidHom = χ) :
    ∃! ξ : fixedTorus φ d →* C, inflateTo φ m d hdiv ξ = χ := by
  obtain ⟨s, rfl⟩ := hdiv
  simpa only [inflateTo_mul φ d s hd] using
    existsUnique_inflate_of_fixed L φ Q hφ d s hQ hQneg (by nlinarith) χ hχ

theorem exists_inflateTo_iff_fixed_of_power (φ : MulAut Lˣ) (Q : ℤ)
    (hφ : ∀ x, φ x = x ^ Q) (m d : ℕ) (hm : 0 < m) (hd : 0 < d)
    (hdiv : d ∣ m) (hQ : Q ^ d ≠ 1) (hQneg : Q ^ d ≠ -1)
    (χ : fixedTorus φ m →* C) :
    (∃ ξ : fixedTorus φ d →* C, inflateTo φ m d hdiv ξ = χ) ↔
      χ.comp (torusAutomorphism φ m ^ d).toMonoidHom = χ := by
  obtain ⟨s, rfl⟩ := hdiv
  simpa only [inflateTo_mul φ d s hd] using
    exists_inflate_iff_fixed L φ Q hφ d s hQ hQneg (by nlinarith) χ

end Scalar

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem card_pow_ne_one (d : ℕ) (hd : 0 < d) : (Nat.card F : ℤ) ^ d ≠ 1 := by
  have h : 1 < Nat.card F ^ d := one_lt_pow' Finite.one_lt_card hd.ne'
  exact ne_of_gt (by exact_mod_cast h)

theorem negative_card_pow_ne_one (d : ℕ) (hd : 0 < d) :
    (-(Nat.card F : ℤ)) ^ d ≠ 1 := by
  intro h
  have habs := congrArg Int.natAbs h
  have hlt : 1 < Nat.card F ^ d := one_lt_pow' Finite.one_lt_card hd.ne'
  simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one] at habs
  omega

theorem linear_normTo_surjective (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    Function.Surjective (normTo (scalarFrobenius F L) m d hdiv) := by
  apply normTo_surjective_of_power L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) m d hm hd hdiv
  have h : 0 ≤ (Nat.card F : ℤ) ^ d := pow_nonneg (by positivity) _
  omega

theorem unitary_normTo_surjective (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m) :
    Function.Surjective (normTo (inverseFrobenius F L) m d hdiv) :=
  normTo_surjective_of_power L _ (-(Nat.card F : ℤ)) (unitary_apply F L)
    m d hm hd hdiv (negative_card_pow_ne_neg_one F d)

variable {C : Type*} [CommGroup C]

theorem linear_existsUnique_inflateTo_of_fixed (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m)
    (χ : fixedTorus (scalarFrobenius F L) m →* C)
    (hχ : χ.comp (torusAutomorphism (scalarFrobenius F L) m ^ d).toMonoidHom = χ) :
    ∃! ξ : fixedTorus (scalarFrobenius F L) d →* C,
      inflateTo (scalarFrobenius F L) m d hdiv ξ = χ := by
  apply existsUnique_inflateTo_of_fixed_of_power L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    m d hm hd hdiv (card_pow_ne_one F d hd) _ χ hχ
  have h : 0 ≤ (Nat.card F : ℤ) ^ d := pow_nonneg (by positivity) _
  omega

theorem unitary_existsUnique_inflateTo_of_fixed (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m)
    (χ : fixedTorus (inverseFrobenius F L) m →* C)
    (hχ : χ.comp (torusAutomorphism (inverseFrobenius F L) m ^ d).toMonoidHom = χ) :
    ∃! ξ : fixedTorus (inverseFrobenius F L) d →* C,
      inflateTo (inverseFrobenius F L) m d hdiv ξ = χ :=
  existsUnique_inflateTo_of_fixed_of_power L _ (-(Nat.card F : ℤ)) (unitary_apply F L)
    m d hm hd hdiv (negative_card_pow_ne_one F d hd)
    (negative_card_pow_ne_neg_one F d) χ hχ

theorem linear_exists_inflateTo_iff_fixed (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m)
    (χ : fixedTorus (scalarFrobenius F L) m →* C) :
    (∃ ξ : fixedTorus (scalarFrobenius F L) d →* C,
      inflateTo (scalarFrobenius F L) m d hdiv ξ = χ) ↔
    χ.comp (torusAutomorphism (scalarFrobenius F L) m ^ d).toMonoidHom = χ := by
  apply exists_inflateTo_iff_fixed_of_power L _ (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x)
    m d hm hd hdiv (card_pow_ne_one F d hd)
  have h : 0 ≤ (Nat.card F : ℤ) ^ d := pow_nonneg (by positivity) _
  omega

theorem unitary_exists_inflateTo_iff_fixed (m d : ℕ)
    (hm : 0 < m) (hd : 0 < d) (hdiv : d ∣ m)
    (χ : fixedTorus (inverseFrobenius F L) m →* C) :
    (∃ ξ : fixedTorus (inverseFrobenius F L) d →* C,
      inflateTo (inverseFrobenius F L) m d hdiv ξ = χ) ↔
    χ.comp (torusAutomorphism (inverseFrobenius F L) m ^ d).toMonoidHom = χ :=
  exists_inflateTo_iff_fixed_of_power L _ (-(Nat.card F : ℤ)) (unitary_apply F L)
    m d hm hd hdiv (negative_card_pow_ne_one F d hd)
    (negative_card_pow_ne_neg_one F d) χ

end Feit.ScalarTorusNormDivisorsR3
