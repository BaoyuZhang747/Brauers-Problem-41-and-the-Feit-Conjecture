import Feit.ChosenOneRowFunctionalR6
import Feit.FiniteSchurTransposeDegreeCastR6

/-! Repeated Newton factors give literal homogeneous tensor monomials.
The degree cast is proved by finite enumeration. Schur transpose removes the
chosen local signs before one-letter extraction; the remaining alphabet is
not included in the scalar field of this operation. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.ChosenNewtonMonomialR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurTransposeR6
open ChosenPowerProductOmegaR6 SupportedSingleAlphabetR6

variable (R : Type*) [Field R] [Algebra ℚ R] (n D : ℕ) (m : Fin D → ℕ)

abbrev Repeated := (i : Fin D) × Fin (m i)

theorem repeated_degree :
    (∑ i : Repeated D m, (i.1.val+1)) = ∑ i : Fin D, m i*(i.val+1) := by
  simp [Fintype.sum_sigma, Nat.mul_comm]

def signedMonomialVector : space R n (∑ i : Fin D, m i*(i.val+1)) :=
  castSpace n (repeated_degree D m)
    (signedPowerProduct R n (fun i : Repeated D m => i.1.val+1))

def positiveMonomialVector : space R n (∑ i : Fin D, m i*(i.val+1)) :=
  castSpace n (repeated_degree D m)
    (positivePowerProduct R n (fun i : Repeated D m => i.1.val+1))

theorem signedMonomialVector_val :
    (signedMonomialVector R n D m).val =
      ∏ i : Fin D, ((-1 : R)^i.val • psum (Fin n) R (i.val+1))^(m i) := by
  simp [signedMonomialVector, signedPowerProduct, Fintype.prod_sigma]

theorem positiveMonomialVector_val :
    (positiveMonomialVector R n D m).val =
      ∏ i : Fin D, (psum (Fin n) R (i.val+1))^(m i) := by
  simp [positiveMonomialVector, positivePowerProduct, Fintype.prod_sigma]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdn : (∑ i : Fin D, m i*(i.val+1)) ≤ n)

include homega in
theorem omega_signedMonomialVector :
    schurTranspose h hb ht R n _ hdn (signedMonomialVector R n D m) =
      positiveMonomialVector R n D m := by
  have hr : (∑ i : Repeated D m, (i.1.val+1)) ≤ n :=
    (repeated_degree D m).trans_le hdn
  unfold signedMonomialVector positiveMonomialVector
  rw [FiniteSchurTransposeDegreeCastR6.schurTranspose_cast h hb ht n
    (repeated_degree D m) hr hdn]
  rw [omega_signedPowerProduct R n _ h hb ht homega (fun _ => Nat.succ_pos _) hr]

include homega in
theorem omega_of_signed_monomial (p : space R n (∑ i : Fin D, m i*(i.val+1)))
    (hp : p.val =
      ∏ i : Fin D, ((-1 : R)^i.val • psum (Fin n) R (i.val+1))^(m i)) :
    (schurTranspose h hb ht R n _ hdn p).val =
      ∏ i : Fin D, (psum (Fin n) R (i.val+1))^(m i) := by
  have he : p = signedMonomialVector R n D m :=
    Subtype.ext (hp.trans (signedMonomialVector_val R n D m).symm)
  rw [he, omega_signedMonomialVector R n D m h hb ht homega hdn,
    positiveMonomialVector_val]

include homega in
theorem oneLetter_omega_signedMonomialVector (v : Fin n) :
    FiniteOneLetterExtractionR6.oneLetter R v
      (schurTranspose h hb ht R n _ hdn (signedMonomialVector R n D m)).val =
      Polynomial.X^(∑ i : Fin D, m i*(i.val+1)) := by
  rw [omega_signedMonomialVector R n D m h hb ht homega hdn,
    positiveMonomialVector_val, map_prod]
  simp only [map_pow, FiniteOneLetterExtractionR6.oneLetter_psum R v _ (Nat.succ_pos _),
    ← pow_mul, Nat.mul_comm, Finset.prod_pow_eq_pow_sum]

end Feit.ChosenNewtonMonomialR6
