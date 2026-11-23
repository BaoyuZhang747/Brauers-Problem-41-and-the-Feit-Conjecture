import Feit.FiniteSignedAdamsSchurR6
import Feit.FiniteSchurAdamsCoordinatesR6
import Feit.PartitionShapeLabelsR3
import Feit.SupportedSingleAlphabetR6

/-! The actual local signed Newton product is a homogeneous symmetric vector.
Its type is obtained from the literal Schur Adams product, with the registered
dual Jacobi--Trudi identity used only to identify its polynomial value. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSignedProductVectorR6
open MvPolynomial FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open PartitionJordanStringsR3 FiniteSchurAdamsCoordinatesR6

variable (R : Type*) [CommRing R] [Algebra ℚ R]
  (n : ℕ) {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (μ : O → YoungDiagram) (hμ : ∀ o, (μ o).card ≤ n)

def transposeShape (o : O) : Shapes n (μ o).card :=
  (allEquiv n (μ o).card (hμ o)).symm ⟨(μ o).transpose, card_transpose (μ o)⟩

omit [Fintype O] [DecidableEq O] in
theorem transposeShape_diagram (o : O) :
    diagram (transposeShape n μ hμ o) = (μ o).transpose :=
  congrArg Subtype.val ((allEquiv n (μ o).card (hμ o)).apply_symm_apply _)

def signedProductVector : space R n (∑ o, w o*(μ o).card) :=
  (-1:R)^(∑ o, (w o-1)*(μ o).card) •
    productVector R w (fun o => (μ o).card) (transposeShape n μ hμ)

omit [DecidableEq O] in
theorem signedProductVector_val
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hw : ∀ o, 0 < w o) :
    (signedProductVector R n w μ hμ).val =
      ∏ o, FiniteNewtonDeterminantR3.diagramExpression
        (fun j => (-1:R)^(w o*j-1) • MvPolynomial.psum (Fin n) R (w o*j)) (μ o) := by
  rw [FiniteSignedAdamsSchurR6.product_signed_adams (Fin n) R hdual w hw μ]
  change (-1:R)^(∑ o, (w o-1)*(μ o).card) •
    (∏ o, expand (w o) (FiniteJacobiTrudiR3.jacobiTrudi (Fin n) R
      (rows (transposeShape n μ hμ o)))) = _
  congr 1
  apply Finset.prod_congr rfl
  intro o _
  rw [PartitionShapeLabelsR3.jacobiTrudi_eq_schur, transposeShape_diagram]

def castVector (d : ℕ) (hd : (∑ o, w o*(μ o).card) = d) : space R n d :=
  SupportedSingleAlphabetR6.castSpace n hd (signedProductVector R n w μ hμ)

theorem castVector_val (d : ℕ) (hd : (∑ o, w o*(μ o).card) = d)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hw : ∀ o, 0 < w o) :
    (castVector R n w μ hμ d hd).val =
      ∏ o, FiniteNewtonDeterminantR3.diagramExpression
        (fun j => (-1:R)^(w o*j-1) • MvPolynomial.psum (Fin n) R (w o*j)) (μ o) := by
  rw [castVector, SupportedSingleAlphabetR6.castSpace_val]
  exact signedProductVector_val R n w μ hμ hdual hw

end Feit.FiniteSignedProductVectorR6
