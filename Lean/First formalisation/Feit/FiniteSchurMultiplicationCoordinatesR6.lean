import Feit.FiniteSchurBranchingInputR6
import Feit.FiniteSchurOmegaAdamsR6
import Feit.YoungDiagramDominoPathsR6

/-! Actual finite Schur multiplication coordinates from the registered
universal one-box Pieri and two-hook Murnaghan--Nakayama identities. The
two-single-box coefficient at a literal removable domino is derived from
the proved unique intermediate Young diagram. Every vector is identified
with its literal product polynomial. No marked or character input occurs. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteSchurMultiplicationCoordinatesR6
open FiniteSchurBranchingInputR6 FiniteSchurTransposeR6
open FiniteSchurHomogeneityR3 FiniteHomogeneousSymmetricR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3 FiniteJacobiTrudiR3
open YoungDiagramRemovableDominoR6 YoungDiagramDominoLegR6 YoungDiagramDominoPathsR6
open MvPolynomial

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)

def partitionBasis (n d : ℕ) (hd : d≤n) :
    Module.Basis (PartitionOf d) ℚ (space ℚ n d) :=
  (schurBasis h hb ht ℚ n d).reindex (allEquiv n d hd)

theorem partitionBasis_val (n d : ℕ) (hd : d≤n) (ν : PartitionOf d) :
    (partitionBasis h hb ht n d hd ν).val=schur (Fin n) ℚ ν.val := by
  rw [partitionBasis,Module.Basis.reindex_apply,schurBasis_apply]
  exact FiniteSchurOmegaAdamsR6.schurVector_partition_val ℚ n d hd ν

def oneBoxVector (n d : ℕ) (hd : d+1≤n) (μ : PartitionOf d) : space ℚ n (d+1) :=
  ∑ν : PartitionOf (d+1), if μ.val≤ν.val then partitionBasis h hb ht n (d+1) hd ν else 0

theorem oneBoxVector_val (hp : OneBoxPieriInput) (n d : ℕ) (hd : d+1≤n)
    (μ : PartitionOf d) :
    (oneBoxVector h hb ht n d hd μ).val=psum (Fin n) ℚ 1*schur (Fin n) ℚ μ.val := by
  rcases μ with ⟨μ,hμ⟩
  subst d
  simpa only [oneBoxVector,Submodule.coe_sum,apply_ite,Submodule.coe_zero,partitionBasis_val]
    using (hp n μ hd).symm

theorem oneBoxVector_repr (n d : ℕ) (hd : d+1≤n) (μ : PartitionOf d)
    (Λ : PartitionOf (d+1)) :
    (partitionBasis h hb ht n (d+1) hd).repr (oneBoxVector h hb ht n d hd μ) Λ=
      if μ.val≤Λ.val then 1 else 0 := by
  simp only [oneBoxVector,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single Λ]
  · split_ifs <;> simp_all
  · intro ν _ hν
    split_ifs <;> simp_all
  · simp

def twoHookVector (n d : ℕ) (hd : d+2≤n) (μ : PartitionOf d) : space ℚ n (d+2) :=
  ∑ν : PartitionOf (d+2), if RemovableDomino ν.val μ.val then
    ((-1:ℚ)^leg ν.val μ.val) • partitionBasis h hb ht n (d+2) hd ν else 0

theorem twoHookVector_val (hm : TwoHookMurnaghanNakayamaInput) (n d : ℕ)
    (hd : d+2≤n) (μ : PartitionOf d) :
    (twoHookVector h hb ht n d hd μ).val=psum (Fin n) ℚ 2*schur (Fin n) ℚ μ.val := by
  rcases μ with ⟨μ,hμ⟩
  subst d
  simpa only [twoHookVector,Submodule.coe_sum,apply_ite,Submodule.coe_zero,
    Submodule.coe_smul,partitionBasis_val] using (hm n μ hd).symm

theorem twoHookVector_repr (n d : ℕ) (hd : d+2≤n) (μ : PartitionOf d)
    (Λ : PartitionOf (d+2)) :
    (partitionBasis h hb ht n (d+2) hd).repr (twoHookVector h hb ht n d hd μ) Λ=
      if RemovableDomino Λ.val μ.val then (-1:ℚ)^leg Λ.val μ.val else 0 := by
  simp only [twoHookVector,map_sum,Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single Λ]
  · split_ifs <;> simp_all
  · intro ν _ hν
    split_ifs <;> simp_all
  · simp

def twoBoxVector (n d : ℕ) (hd : d+2≤n) (μ : PartitionOf d) : space ℚ n (d+2) :=
  ∑ν : PartitionOf (d+1), if μ.val≤ν.val then oneBoxVector h hb ht n (d+1) hd ν else 0

theorem twoBoxVector_val (hp : OneBoxPieriInput) (n d : ℕ) (hd : d+2≤n)
    (μ : PartitionOf d) :
    (twoBoxVector h hb ht n d hd μ).val=(psum (Fin n) ℚ 1)^2*schur (Fin n) ℚ μ.val := by
  have hd1 : d+1≤n := by omega
  calc
    (twoBoxVector h hb ht n d hd μ).val =
        ∑ν : PartitionOf (d+1), if μ.val≤ν.val then
          psum (Fin n) ℚ 1*schur (Fin n) ℚ ν.val else 0 := by
      simp only [twoBoxVector,Submodule.coe_sum,apply_ite,Submodule.coe_zero,
        oneBoxVector_val h hb ht hp]
    _ = psum (Fin n) ℚ 1 *
        ∑ν : PartitionOf (d+1), if μ.val≤ν.val then schur (Fin n) ℚ ν.val else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      split_ifs <;> simp
    _ = psum (Fin n) ℚ 1 * (oneBoxVector h hb ht n d hd1 μ).val := by
      simp only [oneBoxVector,Submodule.coe_sum,apply_ite,Submodule.coe_zero,partitionBasis_val]
    _ = (psum (Fin n) ℚ 1)^2*schur (Fin n) ℚ μ.val := by
      rw [oneBoxVector_val h hb ht hp]
      ring

theorem twoBoxVector_repr (n d : ℕ) (hd : d+2≤n) (μ : PartitionOf d)
    (Λ : PartitionOf (d+2)) :
    (partitionBasis h hb ht n (d+2) hd).repr (twoBoxVector h hb ht n d hd μ) Λ=
      ∑ν : PartitionOf (d+1), if μ.val≤ν.val ∧ ν.val≤Λ.val then (1:ℚ) else 0 := by
  simp only [twoBoxVector,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro ν _
  by_cases hm : μ.val≤ν.val
  · simp only [hm,ite_true,true_and]
    exact oneBoxVector_repr h hb ht n (d+1) hd ν Λ
  · simp [hm]

theorem twoBoxVector_repr_domino (n d : ℕ) (hd : d+2≤n) (μ : PartitionOf d)
    (Λ : PartitionOf (d+2)) (hdom : RemovableDomino Λ.val μ.val) :
    (partitionBasis h hb ht n (d+2) hd).repr (twoBoxVector h hb ht n d hd μ) Λ=1 := by
  rw [twoBoxVector_repr]
  obtain ⟨ν,hν,hunique⟩ := unique_oneBoxPath hdom
  have hcard : ν.card=d+1 := by
    have hc := StaircaseYoungDiagramsR2.card_add_removed hν.1
    rw [hν.2.2.2,μ.property] at hc
    omega
  let ν0 : PartitionOf (d+1) := ⟨ν,hcard⟩
  rw [Finset.sum_eq_single ν0]
  · change (if μ.val≤ν ∧ ν≤Λ.val then (1:ℚ) else 0)=1
    rw [if_pos ⟨hν.1,hν.2.1⟩]
  · intro κ _ hκ
    rw [if_neg]
    intro hh
    have hp : OneBoxPath Λ.val μ.val κ.val := by
      refine ⟨hh.1,hh.2,?_,?_⟩
      · have hc := StaircaseYoungDiagramsR2.card_add_removed hh.2
        rw [κ.property,Λ.property] at hc
        omega
      · have hc := StaircaseYoungDiagramsR2.card_add_removed hh.1
        rw [μ.property,κ.property] at hc
        omega
    exact hκ (Subtype.ext (hunique κ.val hp))
  · simp

end Feit.FiniteSchurMultiplicationCoordinatesR6
