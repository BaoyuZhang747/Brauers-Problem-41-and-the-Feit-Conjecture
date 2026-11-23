import Feit.FiniteTorusNormR3
import Feit.FiniteFrobeniusPowerTransformR3
import Feit.AlgClosedScalarLangR3
import Mathlib.Algebra.Order.Ring.GeomSum

/-! Actual split and inverse-q torus norms are geometric-sum powers.
Over an algebraically closed ambient field the norm is surjective: an
actual root of that power automatically lies in the larger fixed torus.
No abstract torus pairing, norm-surjectivity or character-classification
premise is used. -/

noncomputable section
namespace Feit.ScalarTorusNormR3
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteFrobeniusPowerTransformR3
open scoped BigOperators

section Powers
variable {T : Type*} [CommGroup T] (φ : MulAut T) (Q : ℤ)
  (hφ : ∀ x, φ x = x ^ Q)

include hφ in
theorem aut_pow_zpow (r : ℕ) (x : T) : (φ ^ r) x = x ^ (Q ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', MulAut.mul_apply, hφ, ih, ← zpow_mul, pow_succ]

include hφ in
theorem normProduct_zpow (s : ℕ) (x : T) :
    normProduct φ s x = x ^ (∑ i ∈ Finset.range s, Q ^ i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [normProduct_succ, ih, aut_pow_zpow φ Q hφ, Finset.sum_range_succ, zpow_add]

include hφ in
theorem norm_zpow (r s : ℕ) (x : fixedTorus φ (r*s)) :
    (norm φ r s x).val = x.val ^ (∑ i ∈ Finset.range s, (Q ^ r) ^ i) :=
  normProduct_zpow (φ ^ r) (Q ^ r) (aut_pow_zpow φ Q hφ r) s x.val

end Powers

section Roots
variable (L : Type*) [Field L] [IsAlgClosed L]

theorem units_zpow_surjective (m : ℤ) (hm : m ≠ 0) :
    Function.Surjective (fun x : Lˣ => x ^ m) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa only [zpow_natCast] using
      AlgClosedScalarLangR3.units_pow_surjective L m (by omega)
  · intro y
    obtain ⟨x, hx⟩ := AlgClosedScalarLangR3.units_pow_surjective L m (by omega) y⁻¹
    refine ⟨x, ?_⟩
    dsimp only at hx ⊢
    rw [zpow_neg, zpow_natCast, hx, inv_inv]

theorem norm_surjective_of_power (φ : MulAut Lˣ) (Q : ℤ)
    (hφ : ∀ x, φ x = x ^ Q) (r s : ℕ) (hQ : Q ^ r ≠ -1) (hs : 0 < s) :
    Function.Surjective (norm φ r s) := by
  intro y
  let E : ℤ := ∑ i ∈ Finset.range s, (Q ^ r) ^ i
  have hE : E ≠ 0 := geom_sum_ne_zero hQ hs.ne'
  obtain ⟨x, hx⟩ := units_zpow_surjective L E hE y.val
  dsimp only at hx
  have hy : y.val ^ (Q ^ r - 1) = 1 := by
    rw [zpow_sub, zpow_one, mul_inv_eq_one]
    rw [← aut_pow_zpow φ Q hφ r, aut_pow_apply]
    exact y.property
  have hperiod : (φ ^ (r*s)) x = x := by
    rw [aut_pow_zpow φ Q hφ]
    have he : x ^ (Q ^ (r*s) - 1) = 1 := by
      rw [pow_mul, ← geom_sum_mul (Q ^ r) s, zpow_mul]
      change (x ^ E) ^ (Q ^ r - 1) = 1
      rw [hx]
      exact hy
    simpa only [zpow_sub, zpow_one, mul_inv_eq_one] using he
  let v : fixedTorus φ (r*s) := ⟨x, by
    change φ^[r*s] x = x
    rw [← aut_pow_apply]
    exact hperiod⟩
  refine ⟨v, Subtype.ext ?_⟩
  rw [norm_zpow φ Q hφ]
  exact hx

end Roots

variable (F L : Type*) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]

theorem linear_norm_val (r s : ℕ) (x : fixedTorus (scalarFrobenius F L) (r*s)) :
    (norm (scalarFrobenius F L) r s x).val =
      x.val ^ (∑ i ∈ Finset.range s, (Nat.card F ^ r) ^ i) := by
  have h := norm_zpow (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) r s x
  simpa only [← Nat.cast_pow, ← Nat.cast_sum, zpow_natCast] using h

theorem unitary_norm_val (r s : ℕ) (x : fixedTorus (inverseFrobenius F L) (r*s)) :
    (norm (inverseFrobenius F L) r s x).val =
      x.val ^ (∑ i ∈ Finset.range s, ((-(Nat.card F : ℤ)) ^ r) ^ i) :=
  norm_zpow (inverseFrobenius F L) (-(Nat.card F : ℤ)) (unitary_apply F L) r s x

theorem negative_card_pow_ne_neg_one (r : ℕ) : (-(Nat.card F : ℤ)) ^ r ≠ -1 := by
  intro h
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num at h
  · have habs := congrArg Int.natAbs h
    have hlt : 1 < Nat.card F ^ r := one_lt_pow' Finite.one_lt_card hr.ne'
    simp only [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one] at habs
    omega

variable [IsAlgClosed L]

theorem linear_norm_surjective (r s : ℕ) (hs : 0 < s) :
    Function.Surjective (norm (scalarFrobenius F L) r s) := by
  apply norm_surjective_of_power L (scalarFrobenius F L) (Nat.card F : ℤ)
    (fun x => by simpa only [zpow_natCast] using linear_apply F L x) r s _ hs
  have h : 0 ≤ (Nat.card F : ℤ) ^ r := pow_nonneg (by positivity) _
  omega

theorem unitary_norm_surjective (r s : ℕ) (hs : 0 < s) :
    Function.Surjective (norm (inverseFrobenius F L) r s) :=
  norm_surjective_of_power L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (unitary_apply F L) r s (negative_card_pow_ne_neg_one F r) hs

end Feit.ScalarTorusNormR3
