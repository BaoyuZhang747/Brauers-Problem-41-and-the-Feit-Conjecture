import Feit.FiniteOneLetterExtractionR6
import Feit.StaircaseYoungDiagramsR2
import Feit.FiniteSchurTransposeDegreeCastR6

/-! Chosen-alphabet omega acts on actual homogeneous power-product factors.
The factors may repeat, so every formal Newton monomial is covered by a
finite repeated index set. Local signed powers become positive powers before
literal one-letter evaluation. Coefficients in the other alphabet are kept
outside this pointwise complex-linear operation; no polynomial coefficient
ring is incorrectly treated as a field. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.ChosenPowerProductOmegaR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteNewtonSymmetricVectorsR6
open FiniteNewtonDeterminantR3 StaircaseYoungDiagramsR2 FiniteSchurTransposeR6

private theorem oneBox_card : (staircase 1).card = 1 := by decide

private theorem diagram_oneBox {A : Type*} [CommRing A] [Algebra ℚ A] (P : ℕ → A) :
    diagramExpression P (staircase 1) = P 1 := by
  have hh : (staircase 1).colLen 0 = 1 := by
    rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen]
  unfold diagramExpression
  rw [hh]
  simp [determinant, matrix, signedComplete, complete_succ]

variable (R : Type*) [Field R] [Algebra ℚ R]
  (n : ℕ) {O : Type*} [Fintype O] (w : O → ℕ)

def positivePowerProduct : space R n (∑ o, w o) :=
  ⟨∏ o, psum (Fin n) R (w o), by
    constructor
    · exact IsHomogeneous.prod _ _ _ (fun o _ => psum_homogeneous R n (w o))
    · intro e
      simp only [map_prod, rename_psum]⟩

def signedPowerProduct : space R n (∑ o, w o) :=
  ⟨∏ o, (-1 : R)^(w o-1) • psum (Fin n) R (w o), by
    constructor
    · apply IsHomogeneous.prod
      intro o _
      rw [MvPolynomial.smul_eq_C_mul]
      exact (psum_homogeneous R n (w o)).C_mul _
    · intro e
      simp only [map_prod, map_smul, rename_psum]⟩

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hw : ∀ o, 0 < w o) (hdn : (∑ o, w o) ≤ n)

include homega hw in
theorem omega_signedPowerProduct :
    schurTranspose h hb ht R n (∑ o, w o) hdn (signedPowerProduct R n w) =
      positivePowerProduct R n w := by
  have hd : (∑ o, w o*(staircase 1).card) = ∑ o, w o := by
    simp only [oneBox_card, mul_one]
  have hr : (∑ o, w o*(staircase 1).card) ≤ n := hd.trans_le hdn
  have hp : signedPowerProduct R n w =
      SupportedSingleAlphabetR6.castSpace n hd
        (signedAdamsProductVector R n w (fun _ => staircase 1)) := by
    apply Subtype.ext
    simp only [SupportedSingleAlphabetR6.castSpace_val, signedPowerProduct,
      signedAdamsProductVector, diagram_oneBox, mul_one]
  apply Subtype.ext
  rw [hp, FiniteSchurTransposeDegreeCastR6.schurTranspose_cast h hb ht n hd hr hdn,
    FiniteSchurOmegaFieldR6.omega_signedAdamsProductVector
      h hb ht homega R n w hw (fun _ => staircase 1) hr,
    SupportedSingleAlphabetR6.castSpace_val]
  simp only [adamsProductVector, positivePowerProduct, diagram_oneBox, mul_one]
include homega hw in
theorem oneLetter_omega_signedPowerProduct (v : Fin n) :
    FiniteOneLetterExtractionR6.oneLetter R v
      (schurTranspose h hb ht R n (∑ o, w o) hdn (signedPowerProduct R n w)).val =
      Polynomial.X^(∑ o, w o) := by
  rw [omega_signedPowerProduct R n w h hb ht homega hw hdn]
  change FiniteOneLetterExtractionR6.oneLetter R v (∏ o, psum (Fin n) R (w o)) = _
  rw [map_prod]
  simp only [FiniteOneLetterExtractionR6.oneLetter_psum R v _ (hw _),
    Finset.prod_pow_eq_pow_sum]

include homega hw in
theorem oneLetter_omega_signedPowerProduct_coeff (v : Fin n) (d : ℕ) :
    (FiniteOneLetterExtractionR6.oneLetter R v
      (schurTranspose h hb ht R n (∑ o, w o) hdn (signedPowerProduct R n w)).val).coeff d =
      if (∑ o, w o) = d then 1 else 0 := by
  rw [oneLetter_omega_signedPowerProduct R n w h hb ht homega hw hdn v]
  simp [Polynomial.coeff_X_pow, eq_comm]

end Feit.ChosenPowerProductOmegaR6
