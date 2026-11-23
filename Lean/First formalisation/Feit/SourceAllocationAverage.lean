import Feit.EnumeratedBlockFrobenius

/-! Literal finite-sum normalization of `cla:allocation-average`. -/
noncomputable section
namespace Feit.EnumeratedBlockAllocations
open scoped Pointwise BigOperators
open TwistedAllocationAverage

variable {J K : Type*} [Fintype J] [DecidableEq J] [Field K] [CharZero K]
  (n : J → ℕ) (s : Equiv.Perm J) (hn : ∀ j, n (s j) = n j)

local instance : DecidablePred (FixedAllocation n s) := Classical.decPred _

local instance (T : Subsets n) : Fintype (MulAction.stabilizer (Weyl n) T) :=
  Fintype.ofFinite _
local instance (T : Subsets n) : Fintype (Fiber (W := Weyl n) (frobenius n s hn) T) :=
  Fintype.ofFinite _
local instance (e : Allocations n) : Fintype {T : Subsets n // allocation n T = e} :=
  Fintype.ofFinite _

/-- The total subset in the finite disjoint union of all enumerated blocks. -/
def literalSubset (T : Subsets n) : Finset (Σ j, Fin (n j)) := Finset.univ.sigma T

/-- Every literal subset of the disjoint union has unique block coordinates. -/
def literalSubsetEquiv : Subsets n ≃ Finset (Σ j, Fin (n j)) where
  toFun := literalSubset n
  invFun T j := Finset.univ.filter (fun x => Sigma.mk j x ∈ T)
  left_inv T := by
    funext j
    ext x
    simp [literalSubset]
  right_inv T := by
    ext x
    rcases x with ⟨j, x⟩
    simp [literalSubset]

omit [DecidableEq J] in
@[simp] theorem literalSubset_card (T : Subsets n) : (literalSubset n T).card = size n T := by
  simp [literalSubset, size]

omit [DecidableEq J] in
@[simp] theorem size_representative (e : Allocations n) :
    size n (representative n e) = ∑ j, (e j).val := by simp [size, representative]

omit [DecidableEq J] in
lemma size_allocation (T : Subsets n) : size n T = ∑ j, (allocation n T j).val := rfl

omit [CharZero K] in
/-- Reorder the actual source incidence sum, with `w` first, into twisted fibers. -/
theorem incidence_sum (k : ℕ) (f : Weyl n → Subsets n → K) :
    (∑ w : Weyl n, ∑ T ∈ Finset.univ.filter
      (fun T : Subsets n => size n T = k ∧ w • frobenius n s hn T = T), f w T) =
    ∑ T : Subsets n, if size n T = k then fiberSum (frobenius n s hn) f T else 0 := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : size n T = k
  · simp only [h, true_and, if_true]
    unfold fiberSum
    simpa only [Finset.sum_filter] using (Finset.sum_subtype
      (p := fun w : Weyl n => w • frobenius n s hn T = T)
      (Finset.univ.filter (fun w : Weyl n => w • frobenius n s hn T = T))
      (by simp) (fun w : Weyl n => f w T))
  · simp [h]

/-- Source normalization for a total representative of the incidence-only function.
Every group, representative and stabilizer is constructed from the enumerated blocks. -/
theorem allocation_average (k : ℕ) (f : Weyl n → Subsets n → K)
    (hf : ∀ (y w : Weyl n) (T : Subsets n), w • frobenius n s hn T = T →
      f (y⁻¹ * w * frobeniusAut n s hn y) (y⁻¹ • T) = f w T) :
    (∑ w : Weyl n, ∑ T ∈ Finset.univ.filter
      (fun T : Subsets n => size n T = k ∧ w • frobenius n s hn T = T), f w T) /
        (Fintype.card (Weyl n) : K) =
    ∑ e ∈ Finset.univ.filter (fun e : Allocations n => FixedAllocation n s e ∧ ∑ j, (e j).val = k),
      (∑ v : AllocationStabilizer n e,
        f ((allocationStabilizerEquiv n e).symm v).val (representative n e)) /
          (Fintype.card (AllocationStabilizer n e) : K) := by
  classical
  rw [incidence_sum]
  have hs : (∑ T : Subsets n, if size n T = k then fiberSum (frobenius n s hn) f T else 0) =
      ∑ e : Allocations n, (Fintype.card {T : Subsets n // allocation n T = e} : K) *
        (if (∑ j, (e j).val) = k then fiberSum (frobenius n s hn) f (representative n e) else 0) := by
    rw [← (Equiv.sigmaFiberEquiv (allocation n)).sum_comp
      (fun T => if size n T = k then fiberSum (frobenius n s hn) f T else 0), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    have hconst (T : {T : Subsets n // allocation n T = e}) :
        (if size n T.val = k then fiberSum (frobenius n s hn) f T.val else 0) =
        (if (∑ j, (e j).val) = k then fiberSum (frobenius n s hn) f (representative n e) else 0) := by
      have hsize : size n T.val = ∑ j, (e j).val := by rw [size_allocation, T.property]
      rw [hsize]
      congr 1
      simpa only [T.property] using fiberSum_eq_representative
        (frobeniusAut n s hn) (frobenius n s hn) (frobenius_smul n s hn) f hf
        (allocation n) (representative n) (transitive_allocation n) T.val
    simp only [Equiv.sigmaFiberEquiv_apply, hconst, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  rw [hs, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : FixedAllocation n s e
  · by_cases hk : (∑ j, (e j).val) = k
    · simp only [he, hk, and_self, if_true]
      rw [fiberSum_fixed (frobenius n s hn) f (representative n e)
        (frobenius_representative n s hn e he)]
      have hv : (∑ v : MulAction.stabilizer (Weyl n) (representative n e), f v.val (representative n e)) =
          ∑ v : AllocationStabilizer n e, f ((allocationStabilizerEquiv n e).symm v).val (representative n e) :=
        ((allocationStabilizerEquiv n e).symm.toEquiv.sum_comp
          (fun v : MulAction.stabilizer (Weyl n) (representative n e) => f v.val (representative n e))).symm
      rw [hv]
      have hcard : (Fintype.card {T : Subsets n // allocation n T = e} : K) *
          (Fintype.card (AllocationStabilizer n e) : K) = (Fintype.card (Weyl n) : K) := by
        have hh := classification_card_mul_stabilizer (allocation n) (representative n)
          (allocation_smul n) (allocation_representative n) (transitive_allocation n) e
        rw [representative_stabilizer_card] at hh
        exact_mod_cast hh
      apply (div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mpr
      rw [← hcard]
      ring
    · simp [hk]
  · have hh : ¬ FixedAllocation n s (allocation n (representative n e)) := by simpa using he
    let := fiber_isEmpty_of_not_fixed n s hn (representative n e) hh
    simp [he, fiberSum]

omit [Fintype J] [DecidableEq J] in
/-- The defining incidence condition survives twisted conjugation. -/
theorem conjugate_incidence (y w : Weyl n) (T : Subsets n)
    (h : w • frobenius n s hn T = T) :
    (y⁻¹ * w * frobeniusAut n s hn y) • frobenius n s hn (y⁻¹ • T) = y⁻¹ • T := by
  rw [frobenius_smul]
  simp only [map_inv, mul_smul, smul_inv_smul, h]

/-- Extend an incidence-only function by zero, solely to apply the finite-sum lemma. -/
def incidenceValue (f : (w : Weyl n) → (T : Subsets n) →
    w • frobenius n s hn T = T → K) (w : Weyl n) (T : Subsets n) : K :=
  if h : w • frobenius n s hn T = T then f w T h else 0

omit [CharZero K] [DecidableEq J] in
@[simp] theorem incidenceValue_apply (f : (w : Weyl n) → (T : Subsets n) →
    w • frobenius n s hn T = T → K) (w : Weyl n) (T : Subsets n)
    (h : w • frobenius n s hn T = T) : incidenceValue n s hn f w T = f w T h := by
  simp [incidenceValue, h]

omit [Fintype J] [DecidableEq J] in
lemma allocationStabilizer_incidence (e : Allocations n) (he : FixedAllocation n s e)
    (v : AllocationStabilizer n e) :
    ((allocationStabilizerEquiv n e).symm v).val • frobenius n s hn (representative n e) =
      representative n e := by
  rw [frobenius_representative n s hn e he]
  exact ((allocationStabilizerEquiv n e).symm v).property

local instance (k : ℕ) : Fintype {e : Allocations n // FixedAllocation n s e ∧ ∑ j, (e j).val = k} :=
  Fintype.ofFinite _

/-- `cla:allocation-average` for functions defined only on the actual incidence pairs.
The right hand side is indexed by fixed allocation vectors, not their orbits. -/
theorem allocation_average_incidence (k : ℕ)
    (f : (w : Weyl n) → (T : Subsets n) → w • frobenius n s hn T = T → K)
    (hf : ∀ (y w : Weyl n) (T : Subsets n) (h : w • frobenius n s hn T = T),
      f (y⁻¹ * w * frobeniusAut n s hn y) (y⁻¹ • T)
        (conjugate_incidence n s hn y w T h) = f w T h) :
    (∑ w : Weyl n, ∑ T : {T : Subsets n // size n T = k ∧ w • frobenius n s hn T = T},
      f w T.val T.property.2) / (Fintype.card (Weyl n) : K) =
    ∑ e : {e : Allocations n // FixedAllocation n s e ∧ ∑ j, (e j).val = k},
      (∑ v : AllocationStabilizer n e.val,
        f ((allocationStabilizerEquiv n e.val).symm v).val (representative n e.val)
          (allocationStabilizer_incidence n s hn e.val e.property.1 v)) /
            (Fintype.card (AllocationStabilizer n e.val) : K) := by
  classical
  have hv := allocation_average n s hn k (incidenceValue n s hn f) (by
    intro y w T h
    rw [incidenceValue_apply n s hn f _ _ (conjugate_incidence n s hn y w T h),
      incidenceValue_apply n s hn f _ _ h]
    exact hf y w T h)
  have hl : (∑ w : Weyl n, ∑ T ∈ Finset.univ.filter
      (fun T : Subsets n => size n T = k ∧ w • frobenius n s hn T = T), incidenceValue n s hn f w T) =
      ∑ w : Weyl n, ∑ T : {T : Subsets n // size n T = k ∧ w • frobenius n s hn T = T},
        f w T.val T.property.2 := by
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_subtype
      (p := fun T : Subsets n => size n T = k ∧ w • frobenius n s hn T = T)
      (Finset.univ.filter (fun T : Subsets n => size n T = k ∧ w • frobenius n s hn T = T))
      (by simp)]
    apply Finset.sum_congr rfl
    intro T _
    exact incidenceValue_apply n s hn f w T.val T.property.2
  rw [hl] at hv
  refine hv.trans ?_
  rw [Finset.sum_subtype
    (p := fun e : Allocations n => FixedAllocation n s e ∧ ∑ j, (e j).val = k)
    (Finset.univ.filter (fun e : Allocations n => FixedAllocation n s e ∧ ∑ j, (e j).val = k))
    (by simp)]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  exact (incidenceValue_apply n s hn f _ _
    (allocationStabilizer_incidence n s hn e.val e.property.1 v))

end Feit.EnumeratedBlockAllocations
