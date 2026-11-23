import Feit.TypeA4PairPositiveTorusSubgroupR23
import Feit.TypeA4PairPositivePGroupR23
import Feit.TypeA4PairTorusCoordinatesR23
import Mathlib.GroupTheory.Sylow

/-! Unique T*U coordinates and the actual Sylow subgroup of the SAME positiveB.
The product bijection and subgroup index are derived from the proved splitting;
the p-group and torus coprimality are actual prior conclusions. No global BN
structure or comparison with the original Carter group is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPositiveBSylowR23
open TypeA4PairIntegralRootMatricesR21 TypeA4PairPositiveGeneratedHeightR23
open TypeA4PairQuarterTurnTorusInversionR22 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairPositivePGroupR23 TypeA4PairTorusCoordinatesR23

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def positiveProduct (a : matrixTorus k × positiveGenerated k) : positiveB k :=
  ⟨a.1.val * a.2.val, (positiveB k).mul_mem
    ((show matrixTorus k ≤ positiveB k from le_sup_left) a.1.prop)
    ((show positiveGenerated k ≤ positiveB k from le_sup_right) a.2.prop)⟩

theorem positiveProduct_bijective : Function.Bijective (positiveProduct k) := by
  constructor
  · intro a b h
    apply Subgroup.mul_injective_of_disjoint (matrixTorus_disjoint_positive k)
    exact congrArg Subtype.val h
  · intro b
    obtain ⟨t, ht, u, hu, htu⟩ := (mem_positiveB_iff k b.val).mp b.prop
    refine ⟨(⟨t, ht⟩, ⟨u, hu⟩), ?_⟩
    apply Subtype.ext
    exact htu

def positiveProductEquiv : matrixTorus k × positiveGenerated k ≃ positiveB k :=
  Equiv.ofBijective (positiveProduct k) (positiveProduct_bijective k)

theorem positiveProductEquiv_val (a : matrixTorus k × positiveGenerated k) :
    (positiveProductEquiv k a).val = a.1.val * a.2.val := rfl

theorem positiveB_card :
    Nat.card (positiveB k) = Nat.card (matrixTorus k) * Nat.card (positiveGenerated k) := by
  rw [Nat.card_congr (positiveProductEquiv k).symm, Nat.card_prod]

theorem positive_index [Finite k] :
    ((positiveGenerated k).subgroupOf (positiveB k)).index = Nat.card (matrixTorus k) := by
  let e : (positiveGenerated k).subgroupOf (positiveB k) ≃* positiveGenerated k :=
    Subgroup.subgroupOfEquivOfLe (show positiveGenerated k ≤ positiveB k from le_sup_right)
  have h := ((positiveGenerated k).subgroupOf (positiveB k)).card_mul_index
  rw [Nat.card_congr e.toEquiv, positiveB_card,
    mul_comm (Nat.card (matrixTorus k)) (Nat.card (positiveGenerated k))] at h
  exact mul_left_cancel₀ (Nat.card_pos (α := positiveGenerated k)).ne' h

end Feit.TypeA4PairPositiveBSylowR23

namespace Feit.TypeA4PairPositiveBSylowR23
open TypeA4PairPositiveGeneratedHeightR23 TypeA4PairPositiveTorusSubgroupR23
open TypeA4PairPositivePGroupR23 TypeA4PairTorusCoordinatesR23

variable (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem positive_subgroupOf_isPGroup :
    IsPGroup p ((positiveGenerated k).subgroupOf (positiveB k)) :=
  (positiveGenerated_isPGroup k p).of_equiv
    (Subgroup.subgroupOfEquivOfLe
      (show positiveGenerated k ≤ positiveB k from le_sup_right)).symm

theorem positive_index_not_dvd :
    ¬ p ∣ ((positiveGenerated k).subgroupOf (positiveB k)).index := by
  rw [positive_index]
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp
    (matrixTorus_card_coprime k p)

def positiveSylow : Sylow p (positiveB k) :=
  (positive_subgroupOf_isPGroup k p).toSylow (positive_index_not_dvd k p)

theorem positiveSylow_coe :
    (positiveSylow k p : Subgroup (positiveB k)) =
      (positiveGenerated k).subgroupOf (positiveB k) := rfl

end Feit.TypeA4PairPositiveBSylowR23
