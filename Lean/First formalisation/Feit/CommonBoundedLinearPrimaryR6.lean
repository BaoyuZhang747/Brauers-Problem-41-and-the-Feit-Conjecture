import Feit.FinitePrimaryBasisIndicesR3
import Feit.MultialphabetNormalizedBaseChangeR3
import Feit.FiniteGreenMatrixValuesR3

/-! Actual GL primary coordinates in one common finite scalar alphabet.
The alphabet and variable bound N are independent of the matrix rank r.
All support and shape bounds follow from primary exhaustion and r <= N.
No character-map, induction, or value identity is assumed here. -/

noncomputable section
open scoped BigOperators
universe u w
namespace Feit.CommonBoundedLinearPrimaryR6
open FiniteScalarFrobeniusOrbitsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteMatrixPrimaryExhaustionR3 PrimaryOrbitSupportBoundsR3
open BoundedMatrixPrimaryDataR3 BoundedMatrixPrimaryConjugacyR3
open PartitionShapeEquivalenceR3 FinitePrimaryShapeCoordinatesR3
open MultialphabetSymmetricCoordinatesR3

section Index
variable {O : Type*} [Fintype O] (d : O → ℕ) (N r : ℕ)
  (hr : r ≤ N) (μ : O → YoungDiagram) (hd : ∀ o, 0 < d o)
  (hs : ∑ o, d o * (μ o).card = r)

def boundedIndex : MultialphabetHallLittlewoodBasisR3.Index d N r :=
  ⟨FinitePrimaryBasisIndicesR3.pattern d r μ hd hs, fun o =>
    (allEquiv N (μ o).card
      ((card_le_of_weighted_sum d μ r hd hs o).trans hr)).symm ⟨μ o, rfl⟩⟩

@[simp] theorem boundedIndex_labels (o : O) :
    MultialphabetNormalizedBaseChangeR3.labels d N r
      (boundedIndex d N r hr μ hd hs) o = μ o :=
  congrArg Subtype.val ((allEquiv N (μ o).card
    ((card_le_of_weighted_sum d μ r hd hs o).trans hr)).apply_symm_apply ⟨μ o, rfl⟩)

theorem boundedIndex_eq (ν : O → YoungDiagram)
    (hν : ∑ o, d o * (ν o).card = r) (he : μ = ν) :
    boundedIndex d N r hr μ hd hs = boundedIndex d N r hr ν hd hν := by
  subst ν
  rfl
end Index

variable (F : Type w) [Field F] [Finite F] (L : Type u) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{u,u})
  (N r : ℕ) (hr : r ≤ N)

def data (g : (Matrix (Fin r) (Fin r) F)ˣ) : LinearOrbits F L N → YoungDiagram :=
  fun o => linearOrbitPartition F L hJordan g o.val

def supportEmbedding (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    LinearSupport F L hJordan g ↪ LinearOrbits F L N where
  toFun o := ⟨o.val, by
    rw [← linear_orbit_card_eq_period F L]
    refine ⟨linear_degree_pos F L hJordan g o, ?_⟩
    have ho : linearOrbitDegree F L o.val ≤ r := by
      simpa only [Fintype.card_fin] using linear_degree_le F L hJordan g o
    exact ho.trans hr⟩
  inj' _ _ h := Subtype.ext (congrArg (fun o : LinearOrbits F L N => o.val) h)

include hr in
theorem data_total (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    (∑ o : LinearOrbits F L N, linearDegree F L o * (data F L hJordan N r g o).card) = r := by
  have heq := Fintype.sum_of_injective (supportEmbedding F L hJordan N r hr g)
    (supportEmbedding F L hJordan N r hr g).injective
    (fun o => linearOrbitDegree F L o.val * (linearOrbitPartition F L hJordan g o.val).card)
    (fun o => linearDegree F L o * (data F L hJordan N r g o).card) ?_ ?_
  · rw [← heq]
    simpa only [Fintype.card_fin] using linear_weighted_exhaustion F L hJordan g
  · intro o ho
    have hz : (linearOrbitPartition F L hJordan g o.val).card = 0 := by
      by_contra hn
      apply ho
      exact ⟨⟨o.val, hn⟩, Subtype.ext rfl⟩
    change linearDegree F L o * (linearOrbitPartition F L hJordan g o.val).card = 0
    rw [hz, mul_zero]
  · intro o
    change linearOrbitDegree F L o.val * _ =
      BoundedPermutationOrbitsR3.orbitDegree (scalarFrobenius F L).toEquiv o.val * _
    rw [linear_orbit_card_eq_period]
    rfl

theorem data_conjugate (c g : (Matrix (Fin r) (Fin r) F)ˣ) :
    data F L hJordan N r (c*g*c⁻¹) = data F L hJordan N r g := by
  funext o
  exact congrFun (linearOrbitPartition_conjugate F L hJordan c g) o.val

def index (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    MultialphabetHallLittlewoodBasisR3.Index (linearDegree F L (n := N)) N r :=
  boundedIndex _ N r hr (data F L hJordan N r g)
    (fun o => (linearDegree_bounds F L o).1) (data_total F L hJordan N r hr g)

@[simp] theorem index_labels (g : (Matrix (Fin r) (Fin r) F)ˣ) (o : LinearOrbits F L N) :
    MultialphabetNormalizedBaseChangeR3.labels _ N r (index F L hJordan N r hr g) o =
      data F L hJordan N r g o := boundedIndex_labels _ _ _ _ _ _ _ o

theorem index_conjugate (c g : (Matrix (Fin r) (Fin r) F)ˣ) :
    index F L hJordan N r hr (c*g*c⁻¹) = index F L hJordan N r hr g :=
  boundedIndex_eq _ _ _ _ _ _ _ _ _ (data_conjugate F L hJordan N r c g)

theorem data_zero (g : (Matrix (Fin 0) (Fin 0) F)ˣ) (o : LinearOrbits F L N) :
    (data F L hJordan N 0 g o).card = 0 := by
  exact Nat.eq_zero_of_le_zero (card_le_of_weighted_sum _ _ 0
    (fun o => (linearDegree_bounds F L o).1)
    (data_total F L hJordan N 0 (Nat.zero_le _) g) o)

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

/-- Literal normalized Hall--Littlewood coordinate at the actual matrix data.
The parameter is q, including for a rank-zero matrix in a larger alphabet. -/
def evaluate (P : space ℂ (linearDegree F L (n := N)) N r)
    (g : (Matrix (Fin r) (Fin r) F)ˣ) : ℂ := by
  classical
  exact (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb (algebraMap ℚ ℂ)
    (linearDegree F L (n := N)) N r (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)).repr P
      (index F L hJordan N r hr g)

theorem evaluate_conjugate (P : space ℂ (linearDegree F L (n := N)) N r)
    (c g : (Matrix (Fin r) (Fin r) F)ˣ) :
    evaluate F L hJordan N r hr h hb P (c*g*c⁻¹) =
      evaluate F L hJordan N r hr h hb P g := by
  unfold evaluate
  rw [index_conjugate]

theorem evaluate_add (P Q : space ℂ (linearDegree F L (n := N)) N r)
    (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    evaluate F L hJordan N r hr h hb (P+Q) g =
      evaluate F L hJordan N r hr h hb P g + evaluate F L hJordan N r hr h hb Q g := by
  simp only [evaluate, map_add, Finsupp.add_apply]

theorem evaluate_smul (z : ℂ) (P : space ℂ (linearDegree F L (n := N)) N r)
    (g : (Matrix (Fin r) (Fin r) F)ˣ) :
    evaluate F L hJordan N r hr h hb (z • P) g =
      z * evaluate F L hJordan N r hr h hb P g := by
  simp only [evaluate, map_smul, Finsupp.smul_apply, smul_eq_mul]

end Feit.CommonBoundedLinearPrimaryR6
