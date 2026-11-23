import Feit.FiniteDualOrbitPowersR3
import Feit.FiniteNewtonWeightedCoefficientsR3
import Feit.FiniteGreenNumeratorBoundsR3
import Feit.MultialphabetSymmetricCoordinatesR3

/-! Actual Schur products in genuine finite dual-torus Fourier alphabets.
The power sums are the constructed minimal-degree norm-inflated Fourier
polynomials, not a supplied family. Newton's rational recursion and the
Jacobi--Trudi determinant are the existing literal algebra expressions.

The input labels use the usual Weyl convention, so the Schur label at each
dual orbit is the actual transpose. The unitary sign is
(-1)^(floor(n/2) + sum_phi deg(phi)*n(lambda(phi)^t)).
These conventions are Thiem--Vinroot (2007), (4.4)--(4.5), printed715/PDF9,
as checked by the source reviewer. No irreducible-character comparison,
parametrization, or inhabitant of a published input is asserted here. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualSchurPolynomialsR3
open MvPolynomial FiniteNewtonDeterminantR3 FiniteTorusDualLabelsR3
open FiniteDualOrbitPowersR3 PartitionShapeEquivalenceR3
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteUnitaryEigenKernelProfilesR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
    [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

/-- The actual evaluated Schur determinant for one linear dual orbit. -/
def linearSchur (o : LinearDualOrbits F L n) (μ : YoungDiagram) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  diagramExpression (linearPower F L n o) μ

/-- The actual evaluated Schur determinant for one unitary dual orbit. -/
def unitarySchur (o : UnitaryDualOrbits F L n) (μ : YoungDiagram) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  diagramExpression (unitaryPower F L n o) μ

theorem linearSchur_weighted (o : LinearDualOrbits F L n) (μ : YoungDiagram) :
    (linearSchur F L n o μ).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (linearDegree F L (n := n)) n)
      (FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o *
        μ.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted _ _ _
    (linearPower_weighted F L n o) μ

theorem unitarySchur_weighted (o : UnitaryDualOrbits F L n) (μ : YoungDiagram) :
    (unitarySchur F L n o μ).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (unitaryDegree F L (n := n)) n)
      (FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
        μ.card) :=
  FiniteNewtonWeightedCoefficientsR3.diagramExpression_weighted _ _ _
    (unitaryPower_weighted F L n o) μ

theorem rename_linearSchur (s : ∀ _ : LinearOrbits F L n, Equiv.Perm (Fin n))
    (o : LinearDualOrbits F L n) (μ : YoungDiagram) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (linearSchur F L n o μ) =
      linearSchur F L n o μ := by
  change ((rename (FiniteGreenAlphabetR3.alphabetPermutation n s)).restrictScalars ℚ)
    (diagramExpression (linearPower F L n o) μ) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact linearPower_rename F L n o j s

theorem rename_unitarySchur (s : ∀ _ : UnitaryOrbits F L n, Equiv.Perm (Fin n))
    (o : UnitaryDualOrbits F L n) (μ : YoungDiagram) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (unitarySchur F L n o μ) =
      unitarySchur F L n o μ := by
  change ((rename (FiniteGreenAlphabetR3.alphabetPermutation n s)).restrictScalars ℚ)
    (diagramExpression (unitaryPower F L n o) μ) = _
  rw [map_diagramExpression]
  congr 1
  funext j
  exact unitaryPower_rename F L n o j s

/-- Direct Schur-index product in the convention of TV(4.5). -/
def linearSchurProduct (alpha : LinearLabels F L n) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  ∏ o, linearSchur F L n o (alpha.val o)

def unitaryDirectSchurProduct (alpha : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  ∏ o, unitarySchur F L n o (alpha.val o)

def transposeLinearLabel (lam : LinearLabels F L n) : LinearLabels F L n :=
  ⟨fun o => (lam.val o).transpose, by simpa only [card_transpose] using lam.property⟩

def transposeUnitaryLabel (lam : UnitaryLabels F L n) : UnitaryLabels F L n :=
  ⟨fun o => (lam.val o).transpose, by simpa only [card_transpose] using lam.property⟩

/-- Usual Weyl labels enter componentwise with the literal transpose. This
is an explicit label convention, distinct from the direct Schur index. -/
def linearExpression (lam : LinearLabels F L n) :
    MvPolynomial (LinearOrbits F L n × Fin n) ℂ :=
  ∏ o, linearSchur F L n o (lam.val o).transpose

def unitarySchurProduct (lam : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  ∏ o, unitarySchur F L n o (lam.val o).transpose

/-- The exact weighted statistic of the actual transposed dual label. -/
def unitarySignExponent (lam : UnitaryLabels F L n) : ℕ :=
  n / 2 + ∑ o,
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (lam.val o).transpose

def unitaryExpression (lam : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  (-1 : ℂ) ^ unitarySignExponent F L n lam • unitarySchurProduct F L n lam

def directUnitaryExpression (alpha : UnitaryLabels F L n) :
    MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ :=
  (-1 : ℂ) ^ (n / 2 + ∑ o,
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      FiniteGreenAlphabetR3.partitionStatistic (alpha.val o)) •
    unitaryDirectSchurProduct F L n alpha

theorem linearExpression_eq_direct (lam : LinearLabels F L n) :
    linearExpression F L n lam =
      linearSchurProduct F L n (transposeLinearLabel F L n lam) := rfl

theorem unitaryExpression_eq_direct (lam : UnitaryLabels F L n) :
    unitaryExpression F L n lam =
      directUnitaryExpression F L n (transposeUnitaryLabel F L n lam) := rfl

theorem linearExpression_weighted (lam : LinearLabels F L n) :
    (linearExpression F L n lam).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (linearDegree F L (n := n)) n) n := by
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun o => linearSchur F L n o (lam.val o).transpose)
    (fun o => FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o *
      (lam.val o).transpose.card)
    (fun o _ => linearSchur_weighted F L n o (lam.val o).transpose)
  simpa only [linearExpression, card_transpose, lam.property] using h

theorem unitarySchurProduct_weighted (lam : UnitaryLabels F L n) :
    (unitarySchurProduct F L n lam).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (unitaryDegree F L (n := n)) n) n := by
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun o => unitarySchur F L n o (lam.val o).transpose)
    (fun o => FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      (lam.val o).transpose.card)
    (fun o _ => unitarySchur_weighted F L n o (lam.val o).transpose)
  simpa only [unitarySchurProduct, card_transpose, lam.property] using h

theorem unitaryExpression_weighted (lam : UnitaryLabels F L n) :
    (unitaryExpression F L n lam).IsWeightedHomogeneous
      (FiniteGreenAlphabetR3.weight (unitaryDegree F L (n := n)) n) n :=
  (weightedHomogeneousSubmodule ℂ _ n).smul_mem _
    (unitarySchurProduct_weighted F L n lam)

theorem rename_linearExpression (s : ∀ _ : LinearOrbits F L n, Equiv.Perm (Fin n))
    (lam : LinearLabels F L n) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (linearExpression F L n lam) =
      linearExpression F L n lam := by
  unfold linearExpression
  rw [map_prod]
  exact Finset.prod_congr rfl (fun o _ => rename_linearSchur F L n s o _)

theorem rename_unitaryExpression (s : ∀ _ : UnitaryOrbits F L n, Equiv.Perm (Fin n))
    (lam : UnitaryLabels F L n) :
    rename (FiniteGreenAlphabetR3.alphabetPermutation n s) (unitaryExpression F L n lam) =
      unitaryExpression F L n lam := by
  unfold unitaryExpression unitarySchurProduct
  rw [map_smul, map_prod]
  congr 1
  exact Finset.prod_congr rfl (fun o _ => rename_unitarySchur F L n s o _)

/-- The fixed constructed numerator belongs to the actual coefficient space. -/
def linearVector (lam : LinearLabels F L n) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (linearDegree F L (n := n)) n n :=
  ⟨linearExpression F L n lam, linearExpression_weighted F L n lam,
    fun s => rename_linearExpression F L n s lam⟩

def unitaryVector (lam : UnitaryLabels F L n) :
    MultialphabetSymmetricCoordinatesR3.space ℂ (unitaryDegree F L (n := n)) n n :=
  ⟨unitaryExpression F L n lam, unitaryExpression_weighted F L n lam,
    fun s => rename_unitaryExpression F L n s lam⟩

omit [IsAlgClosed L] in
/-- Every power actually used by one label fits the common degree bound. -/
theorem linear_label_power_bound (lam : LinearLabels F L n)
    (o : LinearDualOrbits F L n) (j : ℕ) (hj : j ≤ (lam.val o).transpose.card) :
    FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o * j ≤ n := by
  classical
  have hi : FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o *
      (lam.val o).card ≤ ∑ a,
      FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n a *
        (lam.val a).card :=
    Finset.single_le_sum (f := fun a =>
      FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n a *
        (lam.val a).card) (fun a _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [lam.property] at hi
  rw [card_transpose] at hj
  exact (Nat.mul_le_mul_left _ hj).trans hi

omit [IsAlgClosed L] in
theorem unitary_label_power_bound (lam : UnitaryLabels F L n)
    (o : UnitaryDualOrbits F L n) (j : ℕ) (hj : j ≤ (lam.val o).transpose.card) :
    FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o * j ≤ n := by
  classical
  have hi : FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o *
      (lam.val o).card ≤ ∑ a,
      FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n a *
        (lam.val a).card :=
    Finset.single_le_sum (f := fun a =>
      FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n a *
        (lam.val a).card) (fun a _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [lam.property] at hi
  rw [card_transpose] at hj
  exact (Nat.mul_le_mul_left _ hj).trans hi

/-- Any alternative computation of the same required-level powers gives
the same determinant. No value at an out-of-range level is used. -/
theorem linearSchur_eq_of_bounded_powers (lam : LinearLabels F L n)
    (o : LinearDualOrbits F L n)
    (P : ℕ → MvPolynomial (LinearOrbits F L n × Fin n) ℂ)
    (hP : ∀ j, 0 < j →
      FiniteTorusDualLabelsR3.degree (scalarFrobenius F L) (commonLevel n) ℂ n o * j ≤ n →
        linearPower F L n o j = P j) :
    linearSchur F L n o (lam.val o).transpose =
      diagramExpression P (lam.val o).transpose := by
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hcard
  exact hP j hj (linear_label_power_bound F L n lam o j hcard)

theorem unitarySchur_eq_of_bounded_powers (lam : UnitaryLabels F L n)
    (o : UnitaryDualOrbits F L n)
    (P : ℕ → MvPolynomial (UnitaryOrbits F L n × Fin n) ℂ)
    (hP : ∀ j, 0 < j →
      FiniteTorusDualLabelsR3.degree (inverseFrobenius F L) (commonLevel n) ℂ n o * j ≤ n →
        unitaryPower F L n o j = P j) :
    unitarySchur F L n o (lam.val o).transpose =
      diagramExpression P (lam.val o).transpose := by
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro j hj hcard
  exact hP j hj (unitary_label_power_bound F L n lam o j hcard)

end Feit.FiniteDualSchurPolynomialsR3
