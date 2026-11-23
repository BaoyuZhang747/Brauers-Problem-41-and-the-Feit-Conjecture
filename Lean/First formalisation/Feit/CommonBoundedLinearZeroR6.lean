import Feit.CommonBoundedLinearPrimaryR6
import Feit.HallLittlewoodDegreeZeroR6

/-! The zero-rank part of the common-alphabet evaluator is the literal
trivial value: its normalized basis vector is the actual polynomial one.
Only the existing Hall--Littlewood zero-adjoining input is used. -/

noncomputable section
open scoped BigOperators Classical
universe u w
namespace Feit.CommonBoundedLinearZeroR6
open MvPolynomial MultialphabetSymmetricCoordinatesR3
open MultialphabetNormalizedBaseChangeR3 CharacteristicBasisNormalizationR3
open FiniteScalarFrobeniusOrbitsR3 CommonBoundedLinearPrimaryR6

def oneVector {O : Type*} [Fintype O] [DecidableEq O] (d : O → ℕ) (N : ℕ) :
    space ℂ d N 0 :=
  ⟨1, isWeightedHomogeneous_one ℂ _, fun _ => map_one _⟩

@[simp] theorem oneVector_val {O : Type*} [Fintype O] [DecidableEq O]
    (d : O → ℕ) (N : ℕ) : (oneVector d N).val = 1 := rfl

private theorem statistic_of_card_zero (μ : YoungDiagram) (hμ : μ.card = 0) :
    FiniteGreenAlphabetR3.partitionStatistic μ = 0 := by
  have hz : μ.colLen 0 = 0 := Nat.eq_zero_of_le_zero
    ((PartitionShapeEquivalenceR3.colLen_le_card μ 0).trans hμ.le)
  unfold FiniteGreenAlphabetR3.partitionStatistic
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  omega

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
private theorem polynomial_of_degree_zero {n d : ℕ}
    (μ : FiniteHomogeneousSymmetricR3.Shapes n d) (hd : d = 0) :
    HallLittlewoodIntegralBasisInputR3.polynomial h μ = 1 := by
  subst d
  exact HallLittlewoodDegreeZeroR6.polynomial_degree_zero h hs μ

include hs in
theorem normalizedBasis_zero {O : Type*} [Fintype O] [DecidableEq O]
    (d : O → ℕ) (N : ℕ) (hd : ∀ o, 0 < d o) (Q : ℚ) (hQ : Q ≠ 0)
    (i : MultialphabetHallLittlewoodBasisR3.Index d N 0) :
    normalizedBasis h hb (algebraMap ℚ ℂ) d N 0 hd Q hQ i = oneVector d N := by
  have hz : ∀ o, (i.1.val o).val = 0 := by intro o; exact Fin.eq_zero (i.1.val o) ▸ rfl
  have hstat : weightedStatistic d (labels d N 0 i) = 0 := by
    unfold weightedStatistic
    apply Finset.sum_eq_zero
    intro o _
    have hc : (labels d N 0 i o).card = 0 := by
      change (PartitionShapeEquivalenceR3.diagram (i.2 o)).card = 0
      rw [PartitionShapeEquivalenceR3.diagram_card, hz]
    rw [statistic_of_card_zero _ hc, mul_zero]
  apply Subtype.ext
  rw [normalizedBasis_val, oneVector_val]
  simp only [normalizingScalar, hstat, Nat.cast_zero, neg_zero, zpow_zero, map_one, one_smul]
  apply Finset.prod_eq_one
  intro o _
  rw [polynomial_of_degree_zero h hs (i.2 o) (hz o), map_one, map_one]

include hs in
theorem normalizedCoordinate_one {O : Type*} [Fintype O] [DecidableEq O]
    (d : O → ℕ) (N : ℕ) (hd : ∀ o, 0 < d o) (Q : ℚ) (hQ : Q ≠ 0)
    (i : MultialphabetHallLittlewoodBasisR3.Index d N 0) :
    (normalizedBasis h hb (algebraMap ℚ ℂ) d N 0 hd Q hQ).repr (oneVector d N) i = 1 := by
  rw [← normalizedBasis_zero h hb hs d N hd Q hQ i]
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same]

variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u,u}) (N : ℕ)

include hs in
theorem evaluate_one (g : (Matrix (Fin 0) (Fin 0) F)ˣ) :
    evaluate F L hJordan N 0 (Nat.zero_le _) h hb
      (oneVector (linearDegree F L (n := N)) N) g = 1 :=
  normalizedCoordinate_one h hb hs _ N _ _ _ _

include hs in
theorem evaluate_constant (z : ℂ) (g : (Matrix (Fin 0) (Fin 0) F)ˣ) :
    evaluate F L hJordan N 0 (Nat.zero_le _) h hb
      (z • oneVector (linearDegree F L (n := N)) N) g = z := by
  rw [evaluate_smul, evaluate_one h hb hs, mul_one]

end Feit.CommonBoundedLinearZeroR6
