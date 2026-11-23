import Feit.FiniteSchurOmegaAdamsR6
import Feit.FiniteNewtonSymmetricMapR6
import Feit.FiniteSchurTransposeBaseChangeR6
import Feit.FiniteSignedProductVectorR6

/-! The proved rational omega identities survive literal coefficient extension
to any rational field, including the complex character field. In particular
the shared actual signed product/cast vector is sent to the unsigned product
of the original diagram Schur factors. All local Adams signs cancel by the
proved involution; no product or coefficient identity is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSchurOmegaFieldR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteSchurTransposeR6
open FiniteSchurSpanningR6 FiniteNewtonSymmetricVectorsR6
open FiniteNewtonSymmetricMapR6 FiniteNewtonDeterminantR3 FiniteJacobiTrudiR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
  (ht : SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (R : Type*) [Field R] [Algebra ℚ R]
  {O : Type*} [Fintype O] (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o)
  (mu : O → YoungDiagram) (hdn : ∑ o, w o*(mu o).card ≤ n)

include homega hw in
theorem omega_adamsProductVector :
    schurTranspose h hb ht R n _ hdn (adamsProductVector R n w mu) =
      signedAdamsProductVector R n w mu := by
  have he := congrArg (coefficientMap (algebraMap ℚ R) n (∑ o, w o*(mu o).card))
    (FiniteSchurOmegaAdamsR6.omega_adamsProductVector h hb ht homega n w hw mu hdn)
  rw [FiniteSchurTransposeBaseChangeR6.coefficientMap_transpose] at he
  change schurTranspose h hb ht R n _ hdn
      (coefficientMap (Algebra.ofId ℚ R).toRingHom n _ (adamsProductVector ℚ n w mu)) =
    coefficientMap (Algebra.ofId ℚ R).toRingHom n _ (signedAdamsProductVector ℚ n w mu) at he
  simpa only [coefficientMap_adamsProductVector, coefficientMap_signedAdamsProductVector] using he

include homega hw in
theorem omega_signedAdamsProductVector :
    schurTranspose h hb ht R n _ hdn (signedAdamsProductVector R n w mu) =
      adamsProductVector R n w mu := by
  rw [← omega_adamsProductVector h hb ht homega R n w hw mu hdn]
  exact schurTranspose_involutive h hb ht R n _ hdn _

variable (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include homega hw hdn hdual in
theorem adamsProductVector_val_schur :
    (adamsProductVector R n w mu).val =
      ∏ o, expand (w o) (schur (Fin n) R (mu o)) := by
  have he := congrArg Subtype.val
    (coefficientMap_adamsProductVector (Algebra.ofId ℚ R) n w mu)
  change MvPolynomial.map (algebraMap ℚ R) (adamsProductVector ℚ n w mu).val =
    (adamsProductVector R n w mu).val at he
  rw [← he, FiniteSchurOmegaAdamsR6.adamsProductVector_val_schur
    h hb ht homega hdual n w hw mu hdn]
  simp only [map_prod, MvPolynomial.map_expand, map_schur]

include homega hw hdual in
theorem omega_signed_product_val (q : space R n (∑ o, w o*(mu o).card))
    (hq : q.val = ∏ o, diagramExpression
      (fun j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j)) (mu o)) :
    (schurTranspose h hb ht R n _ hdn q).val =
      ∏ o, expand (w o) (schur (Fin n) R (mu o)) := by
  have he : q = signedAdamsProductVector R n w mu := Subtype.ext hq
  rw [he, omega_signedAdamsProductVector h hb ht homega R n w hw mu hdn,
    adamsProductVector_val_schur h hb ht homega R n w hw mu hdn hdual]

variable (hmu : ∀ o, (mu o).card ≤ n)

def originalShape (o : O) : Shapes n (mu o).card :=
  (allEquiv n (mu o).card (hmu o)).symm ⟨mu o, rfl⟩

omit [Fintype O] in
theorem originalShape_diagram (o : O) : diagram (originalShape n mu hmu o) = mu o :=
  congrArg Subtype.val ((allEquiv n (mu o).card (hmu o)).apply_symm_apply _)

include homega hw hdual in
theorem omega_signedProductVector :
    schurTranspose h hb ht R n _ hdn
      (FiniteSignedProductVectorR6.signedProductVector R n w mu hmu) =
      FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => (mu o).card)
        (originalShape n mu hmu) := by
  apply Subtype.ext
  rw [omega_signed_product_val h hb ht homega R n w hw mu hdn hdual _
    (FiniteSignedProductVectorR6.signedProductVector_val R n w mu hmu hdual hw)]
  change (∏ o, expand (w o) (schur (Fin n) R (mu o))) =
    ∏ o, expand (w o) (jacobiTrudi (Fin n) R (rows (originalShape n mu hmu o)))
  apply Finset.prod_congr rfl
  intro o _
  rw [PartitionShapeLabelsR3.jacobiTrudi_eq_schur, originalShape_diagram]

include homega hw hdual in
theorem omega_castVector (d : ℕ) (hd : (∑ o, w o*(mu o).card) = d) (hdn : d ≤ n) :
    schurTranspose h hb ht R n d hdn
      (FiniteSignedProductVectorR6.castVector R n w mu hmu d hd) =
      SupportedSingleAlphabetR6.castSpace n hd
        (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => (mu o).card)
          (originalShape n mu hmu)) := by
  subst d
  simpa only [FiniteSignedProductVectorR6.castVector, SupportedSingleAlphabetR6.castSpace] using
    omega_signedProductVector h hb ht homega R n w hw mu hdn hdual hmu

end Feit.FiniteSchurOmegaFieldR6
