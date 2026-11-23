import Feit.FiniteGreenValueCoordinatesR3
import Feit.StandardUnitaryPrimaryDataNR3

/-! Concrete rational value functions on actual finite GL and on the common
standard GU(n). The scalar alphabets, matrix primary partitions, padded
indices, normalized specialized Hall--Littlewood basis and numerator are all
constructed. No class-data argument, character family, or value oracle is
accepted. Conjugacy invariance is derived. Irreducibility and the reference's
usual-label comparison are separate published statements, not conclusions
of this coefficient construction. -/

noncomputable section
universe u v w t
namespace Feit.FiniteGreenMatrixValuesR3
open FiniteScalarFrobeniusOrbitsR3 FinitePrimaryBasisIndicesR3
open FiniteGreenValueCoordinatesR3 PartitionJordanStringsR3
open StandardUnitaryPrimaryDataNR3 CenteredStandardUnitaryGroupR3
open NilpotentJordanBasisInputR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

theorem fieldCard_ne_zero (F : Type*) [Field F] [Finite F] : (Nat.card F : ℚ) ≠ 0 := by
  exact_mod_cast (show Nat.card F ≠ 0 from ne_of_gt (lt_trans Nat.zero_lt_one Finite.one_lt_card))

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I]

def linearValue (lam : PartitionOf (Fintype.card I)) (g : (Matrix I I F)ˣ) : ℚ := by
  classical
  exact linearCoordinate h hb (linearDegree F L) (Fintype.card I)
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
    lam (linearIndex F L hJordan g)

theorem linearValue_conjugate (lam : PartitionOf (Fintype.card I))
    (c g : (Matrix I I F)ˣ) :
    linearValue h hb F L hJordan lam (c*g*c⁻¹) = linearValue h hb F L hJordan lam g := by
  unfold linearValue
  rw [linearIndex_conjugate]

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u,u}) (n : ℕ)

def standardIndex (g : standardGU F K hquad n) :
    Index (unitaryDegree F L (n := n)) n :=
  index _ _ (standardDataN F K L hquad e hJordan n g)
    (fun o => (unitaryDegree_bounds F L o).1)
    (standardDataN_total_degree F K L hquad e hJordan n g)

@[simp] theorem labels_standardIndex (g : standardGU F K hquad n) :
    labels _ _ (standardIndex F K L hquad e hJordan n g) =
      standardDataN F K L hquad e hJordan n g := labels_index _ _ _ _ _

theorem standardIndex_conjugate (c g : standardGU F K hquad n) :
    standardIndex F K L hquad e hJordan n (c*g*c⁻¹) =
      standardIndex F K L hquad e hJordan n g :=
  index_eq_of_data_eq _ _ _ _ _ _ _
    (standardDataN_conjugate F K L hquad e hJordan n c g)

def unitaryValue (lam : PartitionOf n) (g : standardGU F K hquad n) : ℚ := by
  classical
  exact unitaryCoordinate h hb (unitaryDegree F L) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F)) lam
    (standardIndex F K L hquad e hJordan n g)

theorem unitaryValue_conjugate (lam : PartitionOf n) (c g : standardGU F K hquad n) :
    unitaryValue h hb F K L hquad e hJordan n lam (c*g*c⁻¹) =
      unitaryValue h hb F K L hquad e hJordan n lam g := by
  unfold unitaryValue
  rw [standardIndex_conjugate]

end Unitary
end Feit.FiniteGreenMatrixValuesR3
