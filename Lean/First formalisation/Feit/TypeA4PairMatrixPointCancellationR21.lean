import Feit.TypeA4PairPositiveLiftMatrixPointR21
import Feit.ModFiveOrderFourR21
import Mathlib.Algebra.Group.Conj

/-! Powers of the SAME positive-lift matrix word act on the SAME order-five
matrix point by powers of two. The manuscript's order-four residue condition
then selects the first or third word power to cancel the point's p-power.
No order of the matrix word or finite-group identification is asserted. -/
noncomputable section
namespace Feit.TypeA4PairMatrixPointCancellationR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairOrderFiveMatrixPointR21 TypeA4PairPositiveLiftMatrixPointR21

attribute [local instance] rootFintype

variable {k : Type*} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem positiveLiftUnit_pow_inv_matrixPoint (n : ℕ) :
    (positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ * positiveLiftUnit k ^ n =
      matrixPoint hζ ^ (2 ^ n) := by
  induction n with
  | zero => simp only [pow_zero, inv_one, one_mul, mul_one, pow_one]
  | succ n ih =>
      rw [pow_succ (positiveLiftUnit k) n, mul_inv_rev]
      calc
        ((positiveLiftUnit k)⁻¹ * (positiveLiftUnit k ^ n)⁻¹) * matrixPoint hζ *
            (positiveLiftUnit k ^ n * positiveLiftUnit k) =
            (positiveLiftUnit k)⁻¹ * ((positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ *
              positiveLiftUnit k ^ n) * positiveLiftUnit k := by simp only [mul_assoc]
        _ = (positiveLiftUnit k)⁻¹ * (matrixPoint hζ ^ (2 ^ n)) * positiveLiftUnit k := by
          rw [ih]
        _ = ((positiveLiftUnit k)⁻¹ * matrixPoint hζ * positiveLiftUnit k) ^ (2 ^ n) := by
          simpa only [inv_inv] using
            (conj_pow (a := (positiveLiftUnit k)⁻¹) (b := matrixPoint hζ) (i := 2 ^ n)).symm
        _ = (matrixPoint hζ ^ 2) ^ (2 ^ n) := by rw [positiveLiftUnit_inv_matrixPoint hζ]
        _ = matrixPoint hζ ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, pow_succ, Nat.mul_comm 2 (2 ^ n)]

theorem positiveLiftUnit_pow_inv_matrixPoint_pow (p n : ℕ) :
    (positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ ^ p * positiveLiftUnit k ^ n =
      matrixPoint hζ ^ (p * 2 ^ n) := by
  calc
    _ = ((positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ * positiveLiftUnit k ^ n) ^ p := by
      simpa only [inv_inv] using
        (conj_pow (a := (positiveLiftUnit k ^ n)⁻¹) (b := matrixPoint hζ) (i := p)).symm
    _ = (matrixPoint hζ ^ (2 ^ n)) ^ p := by rw [positiveLiftUnit_pow_inv_matrixPoint hζ]
    _ = matrixPoint hζ ^ (p * 2 ^ n) := by rw [← pow_mul, Nat.mul_comm (2 ^ n) p]

theorem matrixPoint_power_cancel (p n : ℕ) (hmod : (p * 2 ^ n) % 5 = 1) :
    (positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ ^ p * positiveLiftUnit k ^ n =
      matrixPoint hζ := by
  have h := pow_mod_orderOf (matrixPoint hζ) (p * 2 ^ n)
  rw [matrixPoint_order hζ, hmod, pow_one] at h
  exact (positiveLiftUnit_pow_inv_matrixPoint_pow hζ p n).trans h.symm

theorem exists_matrixPoint_power_cancel (p : ℕ) (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      (positiveLiftUnit k ^ n)⁻¹ * matrixPoint hζ ^ p * positiveLiftUnit k ^ n =
        matrixPoint hζ := by
  rcases ModFiveOrderFourR21.mod_eq_two_or_three p hp with h | h
  · exact ⟨3, Or.inr rfl, matrixPoint_power_cancel hζ p 3 (by norm_num [Nat.mul_mod, h])⟩
  · exact ⟨1, Or.inl rfl, matrixPoint_power_cancel hζ p 1 (by norm_num [Nat.mul_mod, h])⟩

end Feit.TypeA4PairMatrixPointCancellationR21
