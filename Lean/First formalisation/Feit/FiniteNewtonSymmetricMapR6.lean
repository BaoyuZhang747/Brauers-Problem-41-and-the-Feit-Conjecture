import Feit.FiniteNewtonSymmetricVectorsR6
import Feit.FiniteSchurSpanningR6

/-! Coefficient naturality of the literal positive and signed Adams Newton
product vectors. The proof maps the explicit determinants and power sums.
No Schur or omega compatibility premise is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteNewtonSymmetricMapR6
open MvPolynomial FiniteNewtonDeterminantR3 FiniteHomogeneousSymmetricR3
open FiniteNewtonSymmetricVectorsR6 FiniteSchurSpanningR6

variable {A R : Type*} [CommRing A] [CommRing R] [Algebra ℚ A] [Algebra ℚ R]
  (f : A →ₐ[ℚ] R) (n : ℕ)

theorem map_psum (j : ℕ) :
    MvPolynomial.map f.toRingHom (psum (Fin n) A j) = psum (Fin n) R j := by
  simp only [psum, map_sum, map_pow, map_X]

theorem map_signed_psum (j : ℕ) :
    MvPolynomial.map f.toRingHom ((-1 : A)^(j-1) • psum (Fin n) A j) =
      (-1 : R)^(j-1) • psum (Fin n) R j := by
  simp only [smul_eq_C_mul, map_mul, map_pow,
    map_neg, map_one, map_psum]

variable {O : Type*} [Fintype O] (w : O → ℕ) (mu : O → YoungDiagram)

theorem coefficientMap_adamsProductVector :
    coefficientMap f.toRingHom n (∑ o, w o*(mu o).card)
      (adamsProductVector A n w mu) = adamsProductVector R n w mu := by
  apply Subtype.ext
  change MvPolynomial.map f.toRingHom (∏ o,
    diagramExpression (fun j => psum (Fin n) A (w o*j)) (mu o)) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  have he := map_diagramExpression (MvPolynomial.mapAlgHom f)
    (fun j => psum (Fin n) A (w o*j)) (mu o)
  change MvPolynomial.map f.toRingHom
    (diagramExpression (fun j => psum (Fin n) A (w o*j)) (mu o)) =
    diagramExpression (fun j => MvPolynomial.map f.toRingHom
      (psum (Fin n) A (w o*j))) (mu o) at he
  simpa only [map_psum] using he

theorem coefficientMap_signedAdamsProductVector :
    coefficientMap f.toRingHom n (∑ o, w o*(mu o).card)
      (signedAdamsProductVector A n w mu) = signedAdamsProductVector R n w mu := by
  apply Subtype.ext
  change MvPolynomial.map f.toRingHom (∏ o,
    diagramExpression (fun j => (-1 : A)^(w o*j-1) • psum (Fin n) A (w o*j)) (mu o)) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  have he := map_diagramExpression (MvPolynomial.mapAlgHom f)
    (fun j => (-1 : A)^(w o*j-1) • psum (Fin n) A (w o*j)) (mu o)
  change MvPolynomial.map f.toRingHom (diagramExpression
    (fun j => (-1 : A)^(w o*j-1) • psum (Fin n) A (w o*j)) (mu o)) =
    diagramExpression (fun j => MvPolynomial.map f.toRingHom
      ((-1 : A)^(w o*j-1) • psum (Fin n) A (w o*j))) (mu o) at he
  simpa only [map_signed_psum] using he

end Feit.FiniteNewtonSymmetricMapR6
