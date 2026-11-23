import Feit.BoundedMatrixPrimaryConjugacyR3
import Feit.PartitionShapeEquivalenceR3

/-! Canonical padded Hall--Littlewood indices for actual matrix primary
partitions. The degree bound follows from the genuine weighted primary
exhaustion and positive orbit periods. No class labelling or row bound is
supplied as an extra premise to the matrix specializations. -/

noncomputable section
open scoped BigOperators
universe u v w t
namespace Feit.FinitePrimaryShapeCoordinatesR3
open PartitionShapeEquivalenceR3 FiniteHomogeneousSymmetricR3
open FiniteScalarFrobeniusOrbitsR3 BoundedMatrixPrimaryDataR3
open BoundedMatrixPrimaryConjugacyR3 NilpotentJordanBasisInputR3

section Bounds
variable {O : Type*} [Fintype O] (d : O → ℕ) (μ : O → YoungDiagram) (n : ℕ)

theorem card_le_of_weighted_sum (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) (o : O) : (μ o).card ≤ n := by
  have hterm : d o * (μ o).card ≤ ∑ i, d i * (μ i).card :=
    Finset.single_le_sum (f := fun i => d i * (μ i).card)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ o)
  rw [hs] at hterm
  have hpos := hd o
  nlinarith

def shapeOfWeightedSum (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) (o : O) : Shapes n (μ o).card :=
  (allEquiv n (μ o).card (card_le_of_weighted_sum d μ n hd hs o)).symm ⟨μ o, rfl⟩

@[simp] theorem diagram_shapeOfWeightedSum (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) (o : O) :
    diagram (shapeOfWeightedSum d μ n hd hs o) = μ o :=
  congrArg Subtype.val ((allEquiv n (μ o).card
    (card_le_of_weighted_sum d μ n hd hs o)).apply_symm_apply ⟨μ o, rfl⟩)

@[simp] theorem rows_shapeOfWeightedSum (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) (o : O) (i : Fin n) :
    rows (shapeOfWeightedSum d μ n hd hs o) i = (μ o).rowLen i.val := rfl

end Bounds

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

theorem linear_card_le (o : LinearOrbits F L (Fintype.card I)) :
    (linearData F L hJordan g o).card ≤ Fintype.card I :=
  card_le_of_weighted_sum (linearDegree F L) (linearData F L hJordan g) _
    (fun o => (linearDegree_bounds F L o).1) (linearData_total_degree F L hJordan g) o

def linearShape (o : LinearOrbits F L (Fintype.card I)) :
    Shapes (Fintype.card I) (linearData F L hJordan g o).card :=
  shapeOfWeightedSum (linearDegree F L) (linearData F L hJordan g) _
    (fun o => (linearDegree_bounds F L o).1) (linearData_total_degree F L hJordan g) o

@[simp] theorem diagram_linearShape (o : LinearOrbits F L (Fintype.card I)) :
    diagram (linearShape F L hJordan g o) = linearData F L hJordan g o :=
  diagram_shapeOfWeightedSum _ _ _ _ _ _

@[simp] theorem rows_linearShape (o : LinearOrbits F L (Fintype.card I))
    (i : Fin (Fintype.card I)) :
    rows (linearShape F L hJordan g o) i = (linearData F L hJordan g o).rowLen i.val := rfl

theorem diagram_linearShape_conjugate (c : (Matrix I I F)ˣ)
    (o : LinearOrbits F L (Fintype.card I)) :
    diagram (linearShape F L hJordan (c*g*c⁻¹) o) =
      diagram (linearShape F L hJordan g o) := by
  simp only [diagram_linearShape, linearData_conjugate]

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)

theorem unitary_card_le (o : UnitaryOrbits F L (∑ s, lengths s)) :
    (unitaryData F K L hquad e hJordan lengths g o).card ≤ ∑ s, lengths s :=
  card_le_of_weighted_sum (unitaryDegree F L)
    (unitaryData F K L hquad e hJordan lengths g) _
    (fun o => (unitaryDegree_bounds F L o).1) (unitaryData_total_degree F K L hquad e hJordan lengths g) o

def unitaryShape (o : UnitaryOrbits F L (∑ s, lengths s)) :
    Shapes (∑ s, lengths s) (unitaryData F K L hquad e hJordan lengths g o).card :=
  shapeOfWeightedSum (unitaryDegree F L)
    (unitaryData F K L hquad e hJordan lengths g) _
    (fun o => (unitaryDegree_bounds F L o).1) (unitaryData_total_degree F K L hquad e hJordan lengths g) o

@[simp] theorem diagram_unitaryShape (o : UnitaryOrbits F L (∑ s, lengths s)) :
    diagram (unitaryShape F K L hquad e hJordan lengths g o) =
      unitaryData F K L hquad e hJordan lengths g o :=
  diagram_shapeOfWeightedSum _ _ _ _ _ _

@[simp] theorem rows_unitaryShape (o : UnitaryOrbits F L (∑ s, lengths s))
    (i : Fin (∑ s, lengths s)) :
    rows (unitaryShape F K L hquad e hJordan lengths g o) i =
      (unitaryData F K L hquad e hJordan lengths g o).rowLen i.val := rfl

theorem diagram_unitaryShape_conjugate
    (c : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)
    (o : UnitaryOrbits F L (∑ s, lengths s)) :
    diagram (unitaryShape F K L hquad e hJordan lengths (c*g*c⁻¹) o) =
      diagram (unitaryShape F K L hquad e hJordan lengths g o) := by
  simp only [diagram_unitaryShape, unitaryData_conjugate]

end Unitary
end Feit.FinitePrimaryShapeCoordinatesR3
