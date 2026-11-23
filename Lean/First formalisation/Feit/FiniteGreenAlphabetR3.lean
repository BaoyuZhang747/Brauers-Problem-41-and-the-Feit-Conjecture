import Feit.FiniteNewtonDeterminantR3
import Feit.PartitionJordanStringsR3

/-! The concrete trivial-dual-alphabet expression in the finite Green / Thiem--
Vinroot formula. Each orbit alphabet has n variables of weight equal to the
orbit degree. This constructs the actual grouped power sums, Newton recursion
and determinant, with the literal usual-label transpose and unitary sign.

The finite orbit type and degrees are parameters of this algebraic component.
Their construction from Frobenius, the grouped fixed-point counting theorem,
specialized Hall--Littlewood coordinates, and irreducible-character comparison
are separate obligations. In particular this is not a class-function oracle.
-/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteGreenAlphabetR3
open MvPolynomial FiniteNewtonDeterminantR3

variable {O : Type*} [Fintype O] [DecidableEq O] (d : O → ℕ) (n : ℕ)

abbrev Polynomials := MvPolynomial (O × Fin n) ℚ

def weight (x : O × Fin n) : ℕ := d x.1

/-- The ordinary power sum in one actual orbit alphabet. -/
def alphabetPower (o : O) (r : ℕ) : Polynomials (O := O) n :=
  ∑ j : Fin n, X (o, j) ^ r

/-- Trivial-dual specialization of TV(4.4), grouped by scalar orbit.
The factor d(o) is the orbit size; proving that grouping for actual orbits is
separate from this literal finite polynomial expression. -/
def transformedPower (r : ℕ) : Polynomials (O := O) n :=
  (-1 : ℚ) ^ (r - 1) • ∑ o : O,
    if d o ∣ r then (d o : ℚ) • alphabetPower n o (r / d o) else 0

theorem alphabetPower_weighted (o : O) (r : ℕ) :
    (alphabetPower n o r).IsWeightedHomogeneous (weight d n) (r * d o) := by
  apply IsWeightedHomogeneous.sum
  intro j _
  simpa only [nsmul_eq_mul, Nat.cast_id, weight] using
    (isWeightedHomogeneous_X ℚ (weight d n) (o, j)).pow r

theorem transformedPower_weighted (r : ℕ) :
    (transformedPower d n r).IsWeightedHomogeneous (weight d n) r := by
  unfold transformedPower
  apply (weightedHomogeneousSubmodule ℚ (weight d n) r).smul_mem
  apply IsWeightedHomogeneous.sum
  intro o _
  split_ifs with ho
  · apply (weightedHomogeneousSubmodule ℚ (weight d n) r).smul_mem
    rw [mem_weightedHomogeneousSubmodule]
    simpa only [Nat.div_mul_cancel ho] using alphabetPower_weighted d n o (r / d o)
  · exact isWeightedHomogeneous_zero ℚ (weight d n) r

/-- Independent permutations within each alphabet. -/
def alphabetPermutation (e : ∀ _ : O, Equiv.Perm (Fin n)) : Equiv.Perm (O × Fin n) where
  toFun x := (x.1, e x.1 x.2)
  invFun x := (x.1, (e x.1).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

omit [Fintype O] [DecidableEq O] in
theorem rename_alphabetPower (e : ∀ _ : O, Equiv.Perm (Fin n)) (o : O) (r : ℕ) :
    rename (alphabetPermutation n e) (alphabetPower n o r) = alphabetPower n o r := by
  simp only [alphabetPower, map_sum, map_pow, rename_X]
  exact Equiv.sum_comp (e o) (fun j => (X (o, j) : Polynomials (O := O) n) ^ r)

theorem rename_transformedPower (e : ∀ _ : O, Equiv.Perm (Fin n)) (r : ℕ) :
    rename (alphabetPermutation n e) (transformedPower d n r) = transformedPower d n r := by
  unfold transformedPower
  rw [map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro o _
  split_ifs
  · rw [map_smul, rename_alphabetPower]
  · exact map_zero _

def completeExpression (r : ℕ) : Polynomials (O := O) n :=
  complete (transformedPower d n) r

theorem completeExpression_weighted (r : ℕ) :
    (completeExpression d n r).IsWeightedHomogeneous (weight d n) r :=
  complete_weighted (weight d n) (transformedPower d n) (transformedPower_weighted d n) r

theorem rename_completeExpression (e : ∀ _ : O, Equiv.Perm (Fin n)) (r : ℕ) :
    rename (alphabetPermutation n e) (completeExpression d n r) = completeExpression d n r := by
  unfold completeExpression
  rw [map_complete]
  congr 1
  funext i
  exact rename_transformedPower d n e i

/-- Actual partition statistic n(mu)=sum_i i*mu_i, with zero-based rows. -/
def partitionStatistic (μ : YoungDiagram) : ℕ :=
  ∑ i : Fin (μ.colLen 0), i.val * μ.rowLen i.val

/-- The usual Weyl label lambda enters the characteristic map as lambda^t. -/
def usualExpression (lam : YoungDiagram) : Polynomials (O := O) n :=
  diagramExpression (transformedPower d n) lam.transpose

theorem usualExpression_weighted (lam : YoungDiagram) :
    (usualExpression d n lam).IsWeightedHomogeneous (weight d n) lam.transpose.card := by
  have h := determinant_weighted (weight d n) (transformedPower d n)
    (transformedPower_weighted d n)
    (fun i : Fin (lam.transpose.colLen 0) => lam.transpose.rowLen i.val)
  simpa only [usualExpression, diagramExpression, ← PartitionJordanStringsR3.sum_lengths,
    PartitionJordanStringsR3.lengths] using h

theorem rename_usualExpression (e : ∀ _ : O, Equiv.Perm (Fin n)) (lam : YoungDiagram) :
    rename (alphabetPermutation n e) (usualExpression d n lam) = usualExpression d n lam := by
  unfold usualExpression
  rw [map_diagramExpression]
  congr 1
  funext i
  exact rename_transformedPower d n e i

/-- The TV positive-character sign for the usual (transposed) Weyl label.
This remains a polynomial expression until actual class coordinates and the
general character comparison are supplied. -/
def unitaryExpression (lam : YoungDiagram) : Polynomials (O := O) n :=
  (-1 : ℚ) ^ (n / 2 + partitionStatistic lam.transpose) • usualExpression d n lam

theorem unitaryExpression_weighted (lam : YoungDiagram) :
    (unitaryExpression d n lam).IsWeightedHomogeneous (weight d n) lam.transpose.card :=
  (weightedHomogeneousSubmodule ℚ (weight d n) lam.transpose.card).smul_mem _
    (usualExpression_weighted d n lam)

theorem rename_unitaryExpression (e : ∀ _ : O, Equiv.Perm (Fin n)) (lam : YoungDiagram) :
    rename (alphabetPermutation n e) (unitaryExpression d n lam) = unitaryExpression d n lam := by
  unfold unitaryExpression
  rw [map_smul, rename_usualExpression]

end Feit.FiniteGreenAlphabetR3
