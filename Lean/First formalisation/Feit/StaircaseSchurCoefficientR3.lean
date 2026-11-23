import Feit.HallLittlewoodSchurTriangularityR3
import Feit.PartitionShapeEquivalenceR3
import Feit.StaircaseYoungDiagramsR2

/-! Actual diagram coordinates and the self-transpose staircase specialization
of the integral Schur-to-Hall--Littlewood coefficient. The alphabet has size d
for diagrams of size d, so every partition fits. The signed expression below
is only a polynomial expression; no character-value or multiplicity comparison
is assumed or claimed. Its value1 on the staircase is derived from the proved
diagonal and the literal transposition of its cells.
-/
noncomputable section
open scoped BigOperators
namespace Feit.StaircaseSchurCoefficientR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodSchurTriangularityR3
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 StaircaseYoungDiagramsR2

variable {d : ℕ}

/-- The usual zero-based statistic n(mu), with all rows padded to total size. -/
def statistic (μ : PartitionOf d) : ℕ := ∑ i : Fin d, i.val * μ.val.rowLen i.val

def staircasePartition (a : ℕ) : PartitionOf (staircase a).card := ⟨staircase a, rfl⟩

def staircaseShape (a : ℕ) : Shapes (staircase a).card (staircase a).card :=
  (partitionEquiv _).symm (staircasePartition a)

@[simp] theorem staircaseShape_rows (a : ℕ) (i : Fin (staircase a).card) :
    rows (staircaseShape a) i = a - i.val := by
  rw [staircaseShape, partitionEquiv_symm_rows]
  exact staircase_rowLen a i.val

@[simp] theorem staircasePartition_transpose (a : ℕ) :
    partitionTranspose (staircasePartition a) = staircasePartition a := by
  apply Subtype.ext
  exact staircase_transpose a

@[simp] theorem staircaseShape_transpose (a : ℕ) :
    shapeTranspose (staircaseShape a) = staircaseShape a := by
  simp [shapeTranspose, staircaseShape]

variable (h : NormalizationDivisibilityInput) (hb : IntegralBasisInput h)
variable {S : Type*} [CommRing S]

/-- The exact signed transposed coefficient expression, evaluated as an
integral polynomial at minus q. This is not defined to be a character pairing. -/
def signedTransposeCoefficient (q : S) (ν μ : PartitionOf d) : S :=
  (-1 : S) ^ (statistic (partitionTranspose ν) + statistic μ) *
    evaluatedCoefficient h hb (-q)
      ((partitionEquiv d).symm (partitionTranspose ν)) ((partitionEquiv d).symm μ)

variable (ht : SchurTriangularityInput h)
include ht

theorem self_transpose_signed_diagonal (q : S) (μ : PartitionOf d)
    (hself : μ.val.transpose = μ.val) : signedTransposeCoefficient h hb q μ μ = 1 := by
  have he : partitionTranspose μ = μ := Subtype.ext hself
  rw [signedTransposeCoefficient, he]
  exact signed_diagonal h hb ht q ((partitionEquiv d).symm μ) (statistic μ)

theorem staircase_signed_diagonal (q : S) (a : ℕ) :
    signedTransposeCoefficient h hb q (staircasePartition a) (staircasePartition a) = 1 :=
  self_transpose_signed_diagonal h hb ht q (staircasePartition a) (staircase_transpose a)

theorem staircase_positive_negative_diagonal (q : S) (a : ℕ) :
    evaluatedCoefficient h hb q (staircaseShape a) (staircaseShape a) = 1 ∧
      evaluatedCoefficient h hb (-q) (staircaseShape a) (staircaseShape a) = 1 :=
  positive_negative_diagonal h hb ht q (staircaseShape a)

end Feit.StaircaseSchurCoefficientR3
