import Feit.FinitePrimaryShapeCoordinatesR3
import Feit.MultialphabetExponentCoordinatesR3

/-! Exact sigma indices for the multialphabet Hall--Littlewood basis.
The index is assembled from an actual weighted tuple of Young diagrams;
its inverse labels recover those diagrams literally. Matrix instances use
the already proved primary exhaustion, not an externally supplied label. -/

noncomputable section
open scoped BigOperators
universe u v w t
namespace Feit.FinitePrimaryBasisIndicesR3
open FinitePrimaryShapeCoordinatesR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 MultialphabetExponentCoordinatesR3
open FiniteScalarFrobeniusOrbitsR3 BoundedMatrixPrimaryDataR3
open BoundedMatrixPrimaryConjugacyR3 NilpotentJordanBasisInputR3

section Generic
variable {O : Type*} [Fintype O] (d : O → ℕ) (n : ℕ)

abbrev Index := Σ k : Patterns d n, ∀ o, Shapes n (k.val o).val

def labels (i : Index d n) (o : O) : YoungDiagram := diagram (i.2 o)

theorem labels_total (i : Index d n) : ∑ o, d o * (labels d n i o).card = n := by
  simpa only [labels, diagram_card] using i.1.property

def pattern (μ : O → YoungDiagram) (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) : Patterns d n :=
  ⟨fun o => ⟨(μ o).card, Nat.lt_succ_of_le (card_le_of_weighted_sum d μ n hd hs o)⟩, hs⟩

def index (μ : O → YoungDiagram) (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) : Index d n :=
  ⟨pattern d n μ hd hs, fun o => shapeOfWeightedSum d μ n hd hs o⟩

@[simp] theorem labels_index (μ : O → YoungDiagram) (hd : ∀ o, 0 < d o)
    (hs : ∑ o, d o * (μ o).card = n) : labels d n (index d n μ hd hs) = μ := by
  funext o
  exact diagram_shapeOfWeightedSum d μ n hd hs o

theorem index_eq_of_data_eq (μ ν : O → YoungDiagram) (hd : ∀ o, 0 < d o)
    (hμ : ∑ o, d o * (μ o).card = n) (hν : ∑ o, d o * (ν o).card = n)
    (h : μ = ν) : index d n μ hd hμ = index d n ν hd hν := by subst ν; rfl

end Generic

section Linear
variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {I : Type v} [Fintype I] [DecidableEq I] (g : (Matrix I I F)ˣ)

def linearIndex : Index (linearDegree F L (n := Fintype.card I)) (Fintype.card I) :=
  index _ _ (linearData F L hJordan g) (fun o => (linearDegree_bounds F L o).1)
    (linearData_total_degree F L hJordan g)

@[simp] theorem labels_linearIndex :
    labels _ _ (linearIndex F L hJordan g) = linearData F L hJordan g :=
  labels_index _ _ _ _ _

theorem linearIndex_conjugate (c : (Matrix I I F)ˣ) :
    linearIndex F L hJordan (c*g*c⁻¹) = linearIndex F L hJordan g :=
  index_eq_of_data_eq _ _ _ _ _ _ _ (linearData_conjugate F L hJordan c g)

end Linear

section Unitary
variable (F : Type w) [Field F] [Finite F] (K : Type t) [Field K] [Algebra F K]
  (L : Type u) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K = 2) (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInput.{u, max u v})
  {S : Type v} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (g : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths)

def unitaryIndex : Index (unitaryDegree F L (n := ∑ s, lengths s)) (∑ s, lengths s) :=
  index _ _ (unitaryData F K L hquad e hJordan lengths g)
    (fun o => (unitaryDegree_bounds F L o).1)
    (unitaryData_total_degree F K L hquad e hJordan lengths g)

@[simp] theorem labels_unitaryIndex :
    labels _ _ (unitaryIndex F K L hquad e hJordan lengths g) =
      unitaryData F K L hquad e hJordan lengths g := labels_index _ _ _ _ _

theorem unitaryIndex_conjugate
    (c : CenteredUnitaryFiltrationR2.unitarySubgroup F K hquad lengths) :
    unitaryIndex F K L hquad e hJordan lengths (c*g*c⁻¹) =
      unitaryIndex F K L hquad e hJordan lengths g :=
  index_eq_of_data_eq _ _ _ _ _ _ _
    (unitaryData_conjugate F K L hquad e hJordan lengths c g)

end Unitary
end Feit.FinitePrimaryBasisIndicesR3
