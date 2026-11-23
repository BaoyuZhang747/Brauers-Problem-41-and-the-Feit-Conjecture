import Feit.TypeA4PairMatrixFrobeniusR21
import Feit.TypeA4PairMatrixPointCancellationR21

/-! The SAME original point is fixed by actual coefficient Frobenius followed
by conjugation with the first or third power of the SAME positive-lift word.
The conjugating word itself is coefficient-fixed. No finite-group or field
automorphism identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorrectedMatrixFrobeniusR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveLiftUnitR21
open TypeA4PairOrderFiveMatrixPointR21 TypeA4PairMatrixFrobeniusR21
open TypeA4PairMatrixPointCancellationR21 MatrixGraphFrobeniusR3

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

theorem coefficients_positiveLiftUnit_pow (σ : k ≃+* k) (n : ℕ) :
    coefficients σ (positiveLiftUnit k ^ n) = positiveLiftUnit k ^ n := by
  rw [map_pow, coefficients_positiveLiftUnit]

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

def correctedFrobenius (n : ℕ) : MulAut ((Matrix Index Index k)ˣ) :=
  (coefficients (iterateFrobeniusEquiv k p 1)).trans
    (MulAut.conj (positiveLiftUnit k ^ n)⁻¹)

theorem correctedFrobenius_apply (n : ℕ) (u : (Matrix Index Index k)ˣ) :
    correctedFrobenius k p n u =
      (positiveLiftUnit k ^ n)⁻¹ * coefficients (iterateFrobeniusEquiv k p 1) u *
        positiveLiftUnit k ^ n := by
  simp only [correctedFrobenius, MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]

theorem exists_correctedFrobenius_fixed {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)
    (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficients (iterateFrobeniusEquiv k p 1) (positiveLiftUnit k ^ n) =
        positiveLiftUnit k ^ n ∧
      correctedFrobenius k p n (matrixPoint hζ) = matrixPoint hζ := by
  obtain ⟨n, hn, hcancel⟩ := exists_matrixPoint_power_cancel hζ p hp
  refine ⟨n, hn, coefficients_positiveLiftUnit_pow k _ n, ?_⟩
  rw [correctedFrobenius_apply, frobenius_matrixPoint, pow_one]
  exact hcancel

end Feit.TypeA4PairCorrectedMatrixFrobeniusR21
