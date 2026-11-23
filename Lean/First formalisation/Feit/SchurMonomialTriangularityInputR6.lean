import Feit.FiniteSchurHomogeneityR3
import Feit.FiniteShapeDominanceR3

/-! Narrow universal published input: Macdonald I.6 (6.5), printed p101,
with the distinct-monomial convention I.2 (2.1), printed p18. It concerns
only actual integer Jacobi--Trudi polynomials at sorted partition exponents.
There is no input inhabitant, arbitrary polynomial family, product, Adams
substitution, eta functional or staircase conclusion. Degree zero is proved
from the actual padded determinant, separately from the positive-degree input.
Primary review: work/resume6/source-next/macdonald-schur-monomial-primary-review-v1.json. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SchurMonomialTriangularityInputR6
open MvPolynomial FiniteHomogeneousSymmetricR3 FiniteShapeDominanceR3
open FiniteJacobiTrudiR3

def rowExponent {n d : ℕ} (μ : Shapes n d) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (rows μ)

@[simp] theorem rowExponent_apply {n d : ℕ} (μ : Shapes n d) (i : Fin n) :
    rowExponent μ i = rows μ i := rfl

def SchurMonomialTriangularityInput : Prop :=
  ∀ n d : ℕ, 0<d → ∀ ν : Shapes n d,
    (jacobiTrudi (Fin n) ℤ (rows ν)).coeff (rowExponent ν) = 1 ∧
      ∀ μ : Shapes n d, ¬ Dominates ν μ →
        (jacobiTrudi (Fin n) ℤ (rows ν)).coeff (rowExponent μ) = 0

theorem jacobiTrudi_zero_rows (n r : ℕ) :
    jacobiTrudi (Fin n) ℤ (fun _ : Fin r => 0) = 1 := by
  induction r with
  | zero => exact jacobiTrudi_empty _ _ _
  | succ r ih =>
    have he : (fun _ : Fin (r+1) => (0:ℕ)) = Fin.snoc (fun _ : Fin r => 0) 0 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [he,jacobiTrudi_snoc_zero]
    exact ih

theorem rows_degree_zero {n : ℕ} (ν : Shapes n 0) : rows ν = 0 := by
  funext i
  exact Nat.eq_zero_of_le_zero (show rows ν i ≤ 0 from Nat.le_of_lt_succ (ν.val i).isLt)

theorem monomial_diagonal (ht : SchurMonomialTriangularityInput) {n d : ℕ}
    (ν : Shapes n d) :
    (jacobiTrudi (Fin n) ℤ (rows ν)).coeff (rowExponent ν) = 1 := by
  by_cases hd : 0<d
  · exact (ht n d hd ν).1
  · have hd0 : d=0 := Nat.eq_zero_of_not_pos hd
    subst d
    have he : rowExponent ν=0 := by ext i; simp only [rowExponent_apply,rows_degree_zero,Pi.zero_apply,Finsupp.zero_apply]
    rw [rows_degree_zero,he]
    change (jacobiTrudi (Fin n) ℤ (fun _ : Fin n => 0)).coeff 0 = 1
    rw [jacobiTrudi_zero_rows]
    simp

theorem monomial_eq_zero (ht : SchurMonomialTriangularityInput) {n d : ℕ}
    (ν μ : Shapes n d) (hdom : ¬ Dominates ν μ) :
    (jacobiTrudi (Fin n) ℤ (rows ν)).coeff (rowExponent μ) = 0 := by
  by_cases hd : 0<d
  · exact (ht n d hd ν).2 μ hdom
  · have hd0 : d=0 := Nat.eq_zero_of_not_pos hd
    subst d
    exfalso
    apply hdom
    intro k
    simp only [rowPrefix,paddedRow,rows_degree_zero,Pi.zero_apply,dite_eq_ite,ite_self,
      Finset.sum_const_zero]
    exact Nat.le_refl 0

end Feit.SchurMonomialTriangularityInputR6
