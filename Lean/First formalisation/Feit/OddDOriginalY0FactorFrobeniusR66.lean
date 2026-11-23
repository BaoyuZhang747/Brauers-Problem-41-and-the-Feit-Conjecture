import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring

/-! The actual Y0 A3 / DCC2 calculation, on the SAME scalar root and
Clifford factor. Positive Frobenius is formed only on the commutative
coefficient field. Its given semilinear extension on the Clifford algebra
is a ring hom, not the noncommutative qth-power function.

The root sum d and the exact sign exponent are constructed. The factor
Frobenius equation is derived through the faithful original Clifford map;
no hScalarFactorsCharge, product obstruction, character charge or field
outcome is supplied. Actual Spin membership/projection (A1), basis/component
actions (A2), rational Frobenius attachment (A4) and canonical pairing/GM
specialization (A5-A6) remain separate original attachments.

Source-only candidate: no compilation or output acceptance is claimed. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY0FactorFrobeniusR66

/- Source-only fragment for the actual Y0 A3 exponent.
Required host imports: Mathlib.Algebra.Ring.Parity, Mathlib.Tactic.NormNum,
Mathlib.Tactic.Order, and the core Nat division/modulo lemmas.
No native check has been run for this fragment. -/
private theorem ell2_residue_table (q : ℕ) (hq : Odd q) :
    (q % 8 = 1 ∧ ((q * q - 1) / 8) % 2 = 0) ∨
    (q % 8 = 3 ∧ ((q * q - 1) / 8) % 2 = 1) ∨
    (q % 8 = 5 ∧ ((q * q - 1) / 8) % 2 = 1) ∨
    (q % 8 = 7 ∧ ((q * q - 1) / 8) % 2 = 0) := by
  have hodd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hqpos : 0 < q := by omega
  have hsqpos : 0 < q * q := mul_pos hqpos hqpos
  have h16 : q % 16 < 16 := Nat.mod_lt q (by decide)
  have hquot : (q * q - 1) % 16 / 8 = ((q * q - 1) / 8) % 2 :=
    Nat.mod_mul_right_div_self (q * q - 1) 8 2
  have hsquare : (q * q) % 16 = ((q % 16) * (q % 16)) % 16 :=
    Nat.mul_mod q q 16
  have hcases : q % 16 = 1 ∨ q % 16 = 3 ∨ q % 16 = 5 ∨ q % 16 = 7 ∨
      q % 16 = 9 ∨ q % 16 = 11 ∨ q % 16 = 13 ∨ q % 16 = 15 := by
    omega
  rcases hcases with h | h | h | h | h | h | h | h
  · norm_num [h] at hsquare
    exact Or.inl ⟨by omega, by omega⟩
  · norm_num [h] at hsquare
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · norm_num [h] at hsquare
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · norm_num [h] at hsquare
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · norm_num [h] at hsquare
    exact Or.inl ⟨by omega, by omega⟩
  · norm_num [h] at hsquare
    exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · norm_num [h] at hsquare
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · norm_num [h] at hsquare
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- The compatible eighth-root square root has the actual positive Frobenius sign.
The two ordinary lets use q=p^f and the SAME root sum d=ζ+ζ⁻¹. -/
theorem original_eighth_root_frobenius
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f)) :
    let q := p ^ f
    let d := ζ + ζ⁻¹
    d ^ 2 = 2 ∧ d ≠ 0 ∧
      iterateFrobenius K p f d = (-1) ^ (((q * q - 1) / 8) % 2) * d ∧
      d ^ q / d = (-1) ^ (((q * q - 1) / 8) % 2) := by
  dsimp only
  have h8 : ζ ^ 8 = 1 := hζ.pow_eq_one
  have h4 : ζ ^ 4 = -1 :=
    IsPrimitiveRoot.eq_neg_one_of_two_right
      (IsPrimitiveRoot.pow (by decide : 0 < 8) hζ (by decide : 8 = 4 * 2))
  have h4ne : ζ ^ 4 ≠ 1 :=
    hζ.pow_ne_one_of_pos_of_lt (by decide : (4 : ℕ) ≠ 0) (by decide : 4 < 8)
  have hz : ζ ≠ 0 := hζ.ne_zero (by decide : (8 : ℕ) ≠ 0)
  have htwo : (2 : K) ≠ 0 := by
    intro ht
    have hneg : (-1 : K) = 1 := by linear_combination -ht
    exact h4ne (h4.trans hneg)
  have hi : ζ⁻¹ = -ζ ^ 3 := by
    apply (mul_eq_one_iff_inv_eq₀ hz).mp
    calc
      ζ * (-ζ ^ 3) = -(ζ ^ 4) := by ring
      _ = 1 := by rw [h4]; ring
  have h3 : ζ ^ 3 = -ζ⁻¹ := by rw [hi]; ring
  have h5 : ζ ^ 5 = -ζ := by
    calc
      ζ ^ 5 = ζ ^ 4 * ζ := by ring
      _ = -ζ := by rw [h4]; ring
  have h7 : ζ ^ 7 = ζ⁻¹ := by
    calc
      ζ ^ 7 = ζ ^ 4 * ζ ^ 3 := by ring
      _ = ζ⁻¹ := by rw [h4, h3]; ring
  have hd2 : (ζ + ζ⁻¹) ^ 2 = (2 : K) := by
    rw [hi]
    linear_combination (ζ ^ 2 - 2) * h4
  have hd : ζ + ζ⁻¹ ≠ 0 := by
    intro hzero
    have ht : (0 : K) = 2 := by simpa only [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hd2
    exact htwo ht.symm
  have hmap : iterateFrobenius K p f (ζ + ζ⁻¹) =
      ζ ^ ((p ^ f) % 8) + (ζ ^ ((p ^ f) % 8))⁻¹ := by
    simp only [map_add, map_inv₀, iterateFrobenius_def,
      pow_eq_pow_mod (p ^ f) h8]
  have hsign : iterateFrobenius K p f (ζ + ζ⁻¹) =
      (-1) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * (ζ + ζ⁻¹) := by
    rcases ell2_residue_table (p ^ f) hq with
      ⟨hmod, hell⟩ | ⟨hmod, hell⟩ | ⟨hmod, hell⟩ | ⟨hmod, hell⟩
    · rw [hmap, hmod, hell]
      simp only [pow_one, pow_zero, one_mul]
    · rw [hmap, hmod, hell, pow_one, h3, inv_neg, inv_inv]
      ring
    · rw [hmap, hmod, hell, pow_one, h5, inv_neg]
      ring
    · rw [hmap, hmod, hell, pow_zero, one_mul, h7, inv_inv]
      ring
  have hpower : (ζ + ζ⁻¹) ^ (p ^ f) =
      (-1) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * (ζ + ζ⁻¹) := by
    simpa only [iterateFrobenius_def] using hsign
  exact ⟨hd2, hd, hsign, (div_eq_iff hd).2 hpower⟩

/-- For the literal original factor R=(1+w)/d, derive its Frobenius action.
cliff is the SAME faithful Clifford inclusion, zDual its scalar -1, and
Phi the SAME positive semilinear map fixing the chosen plane product w.
The displayed hFactor is the defining factor expression, not an action or
charge outcome; actual Spin membership of this factor belongs to A1. -/
theorem original_factor_frobenius
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    {A : Type*} [Ring A] [Algebra K A]
    {H : Type*} [Group H]
    (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (Fq : H →* H) (Phi : A →+* A)
    (hIntertwine : ∀ h : H, cliff (Fq h) = Phi (cliff h))
    (hCoefficients : ∀ t : K,
      Phi (algebraMap K A t) = algebraMap K A (iterateFrobenius K p f t))
    (w : A) (hFixed : Phi w = w) (R : H)
    (hFactor : cliff R = algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + w)) :
    Fq R = (zDual : H) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * R := by
  let ell2 := (((p ^ f) * (p ^ f) - 1) / 8) % 2
  let d := ζ + ζ⁻¹
  have hdF : iterateFrobenius K p f d = (-1 : K) ^ ell2 * d :=
    (original_eighth_root_frobenius p f ζ hζ hq).2.2.1
  have hdInv : iterateFrobenius K p f d⁻¹ = (-1 : K) ^ ell2 * d⁻¹ := by
    rw [map_inv₀, hdF, mul_inv_rev, ← inv_pow, inv_neg, inv_one]
    exact mul_comm _ _
  have hR : cliff R = algebraMap K A d⁻¹ * (1 + w) := hFactor
  change Fq R = (zDual : H) ^ ell2 * R
  apply hCliff
  calc
    cliff (Fq R) = Phi (cliff R) := hIntertwine R
    _ = Phi (algebraMap K A d⁻¹ * (1 + w)) := congrArg Phi hR
    _ = algebraMap K A (iterateFrobenius K p f d⁻¹) * (1 + w) := by
      rw [map_mul, hCoefficients, map_add, map_one, hFixed]
    _ = (-1 : A) ^ ell2 * (algebraMap K A d⁻¹ * (1 + w)) := by
      rw [hdInv, map_mul, map_pow, map_neg, map_one]
      simp only [mul_assoc]
    _ = cliff ((zDual : H) ^ ell2 * R) := by
      rw [map_mul, map_pow, hScalar, hR]

end Feit.OddDOriginalY0FactorFrobeniusR66
