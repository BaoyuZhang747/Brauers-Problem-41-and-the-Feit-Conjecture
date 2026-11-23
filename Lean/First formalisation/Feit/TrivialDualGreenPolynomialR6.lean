import Feit.TrivialDualGreenLabelR6
import Feit.FiniteDualGreenCoordinatesR3

/-! Exact full/unipotent Green numerators at the genuine trivial dual orbit.
The proof collapses the actual orbit product and evaluates its finite Fourier
sum; the unitary statistic and coefficient extension are preserved. -/

noncomputable section
open scoped BigOperators
namespace Feit.TrivialDualGreenPolynomialR6
open TrivialDualGreenLabelR6 FiniteTorusDualLabelsR3
open FiniteTorusCharacterFourierR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteDualOrbitPowersR3 FiniteNewtonDeterminantR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ) (hn : 0 < n)

def linearLabel (μ : PartitionOf n) : LinearLabels F L n :=
  singleLabel (scalarFrobenius F L) (commonLevel n) ℂ n hn μ.val μ.property

def unitaryLabel (μ : PartitionOf n) : UnitaryLabels F L n :=
  singleLabel (inverseFrobenius F L) (commonLevel n) ℂ n hn μ.val μ.property

theorem linear_power (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    linearPower F L n (trivialOrbit (scalarFrobenius F L) (commonLevel n) ℂ n hn) j =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.transformedPower (linearDegree F L (n := n)) n j) :=
  trivial_power L (scalarFrobenius F L) (Nat.card F)
    (fun x => by simpa only [zpow_natCast] using FiniteFrobeniusPowerTransformR3.linear_apply F L x)
    (linear_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (linear_finite_periodic F L r hr).to_subtype) n hn j hj hjn

theorem unitary_power (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    unitaryPower F L n (trivialOrbit (inverseFrobenius F L) (commonLevel n) ℂ n hn) j =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.transformedPower (unitaryDegree F L (n := n)) n j) :=
  trivial_power L (inverseFrobenius F L) (-(Nat.card F : ℤ))
    (FiniteFrobeniusPowerTransformR3.unitary_apply F L)
    (unitary_power_conditions F) (commonLevel n) (commonLevel_pos n)
    (fun r hr => (unitary_finite_periodic F L r hr).to_subtype) n hn j hj hjn

theorem linear_expression (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.linearExpression F L n (linearLabel F L n hn μ) =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.usualExpression (linearDegree F L (n := n)) n μ.val) := by
  classical
  unfold FiniteDualSchurPolynomialsR3.linearExpression linearLabel
  rw [Finset.prod_eq_single (trivialOrbit (scalarFrobenius F L) (commonLevel n) ℂ n hn)]
  · simp only [singleLabel_apply, if_pos rfl, ite_true, FiniteDualSchurPolynomialsR3.linearSchur]
    change _ = (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℂ)) _
    rw [FiniteGreenAlphabetR3.usualExpression, map_diagramExpression]
    apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
    intro j hj hjn
    apply linear_power F L n hn j hj
    simpa only [card_transpose, μ.property] using hjn
  · intro o ho hne
    simp only [singleLabel_apply, if_neg hne, FiniteDualSchurPolynomialsR3.linearSchur]
    apply DualSchurCoefficientFieldR4.diagramExpression_of_card_zero
    rw [card_transpose]
    rfl
  · simp

theorem unitary_schur_product (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.unitarySchurProduct F L n (unitaryLabel F L n hn μ) =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.usualExpression (unitaryDegree F L (n := n)) n μ.val) := by
  classical
  unfold FiniteDualSchurPolynomialsR3.unitarySchurProduct unitaryLabel
  rw [Finset.prod_eq_single (trivialOrbit (inverseFrobenius F L) (commonLevel n) ℂ n hn)]
  · simp only [singleLabel_apply, if_pos rfl, ite_true, FiniteDualSchurPolynomialsR3.unitarySchur]
    change _ = (MvPolynomial.mapAlgHom (Algebra.ofId ℚ ℂ)) _
    rw [FiniteGreenAlphabetR3.usualExpression, map_diagramExpression]
    apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
    intro j hj hjn
    apply unitary_power F L n hn j hj
    simpa only [card_transpose, μ.property] using hjn
  · intro o ho hne
    simp only [singleLabel_apply, if_neg hne, FiniteDualSchurPolynomialsR3.unitarySchur]
    apply DualSchurCoefficientFieldR4.diagramExpression_of_card_zero
    rw [card_transpose]
    rfl
  · simp

theorem unitary_sign (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.unitarySignExponent F L n (unitaryLabel F L n hn μ) =
      n/2 + FiniteGreenAlphabetR3.partitionStatistic μ.val.transpose := by
  classical
  unfold FiniteDualSchurPolynomialsR3.unitarySignExponent unitaryLabel
  congr 1
  rw [Finset.sum_eq_single (trivialOrbit (inverseFrobenius F L) (commonLevel n) ℂ n hn)]
  · simp only [singleLabel_apply, if_pos rfl, ite_true, trivial_degree, one_mul]
  · intro o ho hne
    simp only [singleLabel_apply, if_neg hne]
    have hz : FiniteGreenAlphabetR3.partitionStatistic (⊥ : YoungDiagram).transpose = 0 := by
      have ht : (⊥ : YoungDiagram).transpose = ⊥ := by ext x; simp
      rw [ht]
      unfold FiniteGreenAlphabetR3.partitionStatistic
      apply Finset.sum_eq_zero
      intro i _
      exact False.elim (YoungDiagram.notMem_bot (i.val, 0)
        (YoungDiagram.mem_iff_lt_colLen.mpr i.isLt))
    rw [hz, mul_zero]
  · simp

theorem unitary_expression (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.unitaryExpression F L n (unitaryLabel F L n hn μ) =
    MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenAlphabetR3.unitaryExpression (unitaryDegree F L (n := n)) n μ.val) := by
  rw [FiniteDualSchurPolynomialsR3.unitaryExpression, unitary_sign,
    unitary_schur_product]
  simp only [FiniteGreenAlphabetR3.unitaryExpression, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.map_C, map_pow, map_neg, map_one]

theorem linear_vector (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.linearVector F L n (linearLabel F L n hn μ) =
    MultialphabetSymmetricBaseChangeR3.mapCoefficients (algebraMap ℚ ℂ)
      (FiniteGreenNumeratorVectorsR3.linearVector (linearDegree F L (n := n)) n μ) := by
  apply Subtype.ext
  exact linear_expression F L n hn μ

theorem unitary_vector (μ : PartitionOf n) :
    FiniteDualSchurPolynomialsR3.unitaryVector F L n (unitaryLabel F L n hn μ) =
    MultialphabetSymmetricBaseChangeR3.mapCoefficients (algebraMap ℚ ℂ)
      (FiniteGreenNumeratorVectorsR3.unitaryVector (unitaryDegree F L (n := n)) n μ) := by
  apply Subtype.ext
  exact unitary_expression F L n hn μ

end Feit.TrivialDualGreenPolynomialR6
