import Feit.TypeA4PairPositiveFourthCertificateR22
import Feit.TypeA4PairMatrixPointCancellationR21

/-! Exact order of the SAME positive-lift matrix unit, detected by its
actual action on the SAME primitive order-five matrix point. WORK only. -/
noncomputable section
namespace Feit.TypeA4PairPositiveLiftUnitOrderR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairOrderFiveMatrixPointR21 TypeA4PairMatrixPointCancellationR21
open TypeA4PairPositiveFourthCertificateR22

attribute [local instance] rootFintype

variable {k : Type*} [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

include hζ

theorem positiveLiftUnit_square_ne_one : positiveLiftUnit k ^ 2 ≠ 1 := by
  intro h
  have hc := positiveLiftUnit_pow_inv_matrixPoint hζ 2
  rw [h, inv_one, one_mul, mul_one] at hc
  have hs : matrixPoint hζ ^ 1 = matrixPoint hζ ^ 4 := by
    simpa only [pow_one, show (2 : ℕ) ^ 2 = 4 by norm_num] using hc
  have hm := (pow_inj_mod (x := matrixPoint hζ) (n := 1) (m := 4)).mp hs
  rw [matrixPoint_order hζ] at hm
  norm_num at hm

theorem positiveLiftUnit_order : orderOf (positiveLiftUnit k) = 4 := by
  have h : orderOf (positiveLiftUnit k) = (2 : ℕ) ^ (1 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using positiveLiftUnit_square_ne_one hζ)
      (by simpa using positiveLiftUnit_pow_four k)
  simpa using h

end Feit.TypeA4PairPositiveLiftUnitOrderR23
