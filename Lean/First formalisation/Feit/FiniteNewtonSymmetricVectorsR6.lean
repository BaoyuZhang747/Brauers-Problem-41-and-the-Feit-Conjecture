import Feit.FiniteNewtonWeightedCoefficientsR3
import Feit.FiniteHomogeneousSymmetricR3

/-! The literal positive and signed Adams Newton products are actual vectors
in their homogeneous symmetric spaces. These membership proofs use only the
explicit recursion/determinant, power-sum homogeneity and permutation symmetry.
No omega, Schur basis or character input is used. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteNewtonSymmetricVectorsR6
open MvPolynomial FiniteNewtonDeterminantR3 FiniteHomogeneousSymmetricR3

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ)

theorem psum_homogeneous (j : ℕ) : (psum (Fin n) R j).IsHomogeneous j :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i j)

theorem diagram_homogeneous (w : ℕ) (P : ℕ → MvPolynomial (Fin n) R)
    (hP : ∀ j, (P j).IsHomogeneous (w*j)) (mu : YoungDiagram) :
    (diagramExpression P mu).IsHomogeneous (w*mu.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted (fun _ => 1) w P hP mu

theorem diagram_symmetric (P : ℕ → MvPolynomial (Fin n) R)
    (hP : ∀ j, (P j).IsSymmetric) (mu : YoungDiagram) :
    (diagramExpression P mu).IsSymmetric := by
  intro e
  have hm := map_diagramExpression
    ((MvPolynomial.rename e).restrictScalars ℚ) P mu
  change MvPolynomial.rename e (diagramExpression P mu) = _ at hm
  rw [hm]
  congr 1
  funext j
  exact hP j e

variable {O : Type*} [Fintype O] (w : O → ℕ) (mu : O → YoungDiagram)

def adamsProductVector : space R n (∑ o, w o*(mu o).card) :=
  ⟨∏ o, diagramExpression (fun j => psum (Fin n) R (w o*j)) (mu o), by
    constructor
    · apply IsHomogeneous.prod
      intro o _
      exact diagram_homogeneous R n (w o) _ (fun j => psum_homogeneous R n _) _
    · intro e
      simp only [map_prod]
      apply Finset.prod_congr rfl
      intro o _
      exact diagram_symmetric R n _ (fun j => psum_isSymmetric (Fin n) R _) _ e⟩

def signedAdamsProductVector : space R n (∑ o, w o*(mu o).card) :=
  ⟨∏ o, diagramExpression
    (fun j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j)) (mu o), by
    constructor
    · apply IsHomogeneous.prod
      intro o _
      apply diagram_homogeneous R n (w o)
      intro j
      rw [MvPolynomial.smul_eq_C_mul]
      exact (psum_homogeneous R n _).C_mul _
    · intro e
      simp only [map_prod]
      apply Finset.prod_congr rfl
      intro o _
      apply diagram_symmetric R n
      intro j e
      simp only [map_smul, rename_psum]⟩

@[simp] theorem adamsProductVector_val :
    (adamsProductVector R n w mu).val =
      ∏ o, diagramExpression (fun j => psum (Fin n) R (w o*j)) (mu o) := rfl

@[simp] theorem signedAdamsProductVector_val :
    (signedAdamsProductVector R n w mu).val =
      ∏ o, diagramExpression
        (fun j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j)) (mu o) := rfl

end Feit.FiniteNewtonSymmetricVectorsR6
