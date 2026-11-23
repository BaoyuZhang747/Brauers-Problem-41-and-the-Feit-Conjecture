import Feit.CentralCharacter
import Feit.CharacterTypes
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-! The y=0 part of the SAME original product-lift charge calculation.
The ordered factors T,R_j, their pointwise component/Frobenius action, and the
actual designated central duality/coordinate interpretation remain explicit.
The product action, Lang obstruction and two evaluated charges are derived.
No full type-D P/Q classification or general Clifford theory is reconstructed.
Manuscript odd_d_equal_cusps.tex84-143; original attachment exclusions at
source152[177] remain, and the y0 field caller has a separate FULL gate. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Matrix
namespace Feit.OddDOriginalY0ProductChargeR66

private theorem central_map_prod {H : Type} [Group H]
    (z : Subgroup.center H) (f : H →* H) (e : ℕ) (R : List H)
    (hf : ∀ v ∈ R, f v = (z : H) ^ e * v) :
    f R.prod = (z : H) ^ (R.length * e) * R.prod := by
  induction R with
  | nil => simp
  | cons v R ih =>
    have hv : f v = (z : H) ^ e * v := hf v (by simp)
    have hR : ∀ w ∈ R, f w = (z : H) ^ e * w := by
      intro w hw
      exact hf w (by simp only [List.mem_cons]; exact Or.inr hw)
    have hc : v * (z : H) ^ (R.length * e) = (z : H) ^ (R.length * e) * v :=
      Subgroup.mem_center_iff.mp ((Subgroup.center H).pow_mem z.property _) v
    rw [List.prod_cons, map_mul, hv, ih hR]
    calc
      ((z : H) ^ e * v) * ((z : H) ^ (R.length * e) * R.prod) =
          (z : H) ^ e * (v * (z : H) ^ (R.length * e)) * R.prod := by
        simp only [mul_assoc]
      _ = (z : H) ^ e * ((z : H) ^ (R.length * e) * v) * R.prod := by rw [hc]
      _ = (z : H) ^ (e + R.length * e) * (v * R.prod) := by
        rw [pow_add]
        simp only [mul_assoc]
      _ = (z : H) ^ ((v :: R).length * e) * (v * R.prod) := by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem two_standard_pairing_values (n : ℕ) (i : Fin n) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) : ℝ) : ℂ)) = 1 ∧
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (((Pi.single i (1 : ℝ)) ⬝ᵥ (fun _ : Fin n => (1 / 2 : ℝ)) : ℝ) : ℂ)) = -1 := by
  constructor
  · simpa only [single_one_dotProduct, Pi.single_eq_same, Complex.ofReal_one, mul_one]
      using Complex.exp_two_pi_mul_I
  · have hscale : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    simpa only [single_one_dotProduct, hscale] using Complex.exp_pi_mul_I

/-- From actual factor actions and the same dual pairing, derive both y0 charges. -/
theorem original_y0_product_charge
    {H N : Type} [Group H] [Group N] [Finite N]
    (zDual : Subgroup.center H) (hzDual : zDual ^ 2 = 1)
    (T : H) (R : List H) (k : MulAut H) (Fq : H →* H)
    (ell2 x a r : ℕ)
    (hkz : k (zDual : H) = zDual)
    (hkT : k T = (zDual : H) * T) (hkR : ∀ v ∈ R, k v = v)
    (hFqT : Fq T = T) (hFqR : ∀ v ∈ R, Fq v = (zDual : H) ^ ell2 * v)
    (chi : Irr N) (z0 omega : Subgroup.center N)
    (pair : Subgroup.center H →* (Subgroup.center N →* ℂˣ))
    (n : ℕ) (i : Fin n)
    (hCoordZero : (pair zDual z0 : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single i (1 : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ)) : ℝ) : ℂ)))
    (hCoordOmega : (pair zDual omega : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (((Pi.single i (1 : ℝ)) ⬝ᵥ (fun _ : Fin n => (1 / 2 : ℝ)) : ℝ) : ℂ)))
    (hDuality : ∀ z : Subgroup.center H,
      (z : H) = ((k ^ (x + a * r)).toMonoidHom.comp Fq) (T * R.prod) * (T * R.prod)⁻¹ →
      chi.realization.centralCharacter = pair z) :
    k (T * R.prod) = (zDual : H) * (T * R.prod) ∧
    Fq (T * R.prod) = (zDual : H) ^ (R.length * ell2) * (T * R.prod) ∧
    ((k ^ (x + a * r)).toMonoidHom.comp Fq) (T * R.prod) * (T * R.prod)⁻¹ =
      (zDual : H) ^ (x + a * r + R.length * ell2) ∧
    (chi.realization.centralCharacter z0 : ℂ) = 1 ∧
    (chi.realization.centralCharacter omega : ℂ) = (-1) ^ (x + a * r + R.length * ell2) := by
  have hkProd : k R.prod = R.prod := by
    have hh := central_map_prod zDual k.toMonoidHom 0 R (by
      intro v hv
      change k v = (zDual : H) ^ 0 * v
      simpa only [pow_zero, one_mul] using hkR v hv)
    change k R.prod = (zDual : H) ^ (R.length * 0) * R.prod at hh
    simpa only [Nat.mul_zero, pow_zero, one_mul] using hh
  have hkS : k (T * R.prod) = (zDual : H) * (T * R.prod) := by
    rw [map_mul, hkT, hkProd, mul_assoc]
  have hFqS : Fq (T * R.prod) =
      (zDual : H) ^ (R.length * ell2) * (T * R.prod) := by
    have hc : T * (zDual : H) ^ (R.length * ell2) =
        (zDual : H) ^ (R.length * ell2) * T :=
      Subgroup.mem_center_iff.mp ((Subgroup.center H).pow_mem zDual.property _) T
    rw [map_mul, hFqT, central_map_prod zDual Fq ell2 R hFqR, ← mul_assoc, hc, mul_assoc]
  have hkPowZ : ∀ m : ℕ, (k ^ m) (zDual : H) = zDual := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, hkz]
  have hkPowS : ∀ m : ℕ, (k ^ m) (T * R.prod) = (zDual : H) ^ m * (T * R.prod) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, hkz, hkS,
        ← mul_assoc, ← pow_succ]
  have hObstruction :
      ((k ^ (x + a * r)).toMonoidHom.comp Fq) (T * R.prod) * (T * R.prod)⁻¹ =
        (zDual : H) ^ (x + a * r + R.length * ell2) := by
    change (k ^ (x + a * r)) (Fq (T * R.prod)) * (T * R.prod)⁻¹ = _
    rw [hFqS, map_mul, map_pow, hkPowZ, hkPowS]
    calc
      ((zDual : H) ^ (R.length * ell2) *
          ((zDual : H) ^ (x + a * r) * (T * R.prod))) * (T * R.prod)⁻¹ =
        ((zDual : H) ^ (R.length * ell2) * (zDual : H) ^ (x + a * r)) *
          ((T * R.prod) * (T * R.prod)⁻¹) := by simp only [mul_assoc]
      _ = (zDual : H) ^ (R.length * ell2 + (x + a * r)) := by
        rw [mul_inv_cancel, mul_one, ← pow_add]
      _ = (zDual : H) ^ (x + a * r + R.length * ell2) := by rw [Nat.add_comm]
  have hCentral : chi.realization.centralCharacter =
      pair (zDual ^ (x + a * r + R.length * ell2)) :=
    hDuality _ hObstruction.symm
  have hPairZero : (pair zDual z0 : ℂ) = 1 :=
    hCoordZero.trans (two_standard_pairing_values n i).1
  have hPairOmega : (pair zDual omega : ℂ) = -1 :=
    hCoordOmega.trans (two_standard_pairing_values n i).2
  refine ⟨hkS, hFqS, hObstruction, ?_, ?_⟩
  · rw [hCentral, map_pow]
    change (pair zDual z0 : ℂ) ^ (x + a * r + R.length * ell2) = 1
    rw [hPairZero, one_pow]
  · rw [hCentral, map_pow]
    change (pair zDual omega : ℂ) ^ (x + a * r + R.length * ell2) = _
    rw [hPairOmega]

end Feit.OddDOriginalY0ProductChargeR66
