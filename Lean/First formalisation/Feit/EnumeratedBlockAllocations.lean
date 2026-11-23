import Feit.TwistedAllocationAverage
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-! Actual products of symmetric groups acting on enumerated blocks. -/
noncomputable section
namespace Feit.EnumeratedBlockAllocations
open scoped Pointwise BigOperators

section SingleBlock
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
lemma perm_stabilizes_iff (s : Finset X) (w : Equiv.Perm X) :
    w • s = s ↔ ∀ x, w x ∈ s ↔ x ∈ s := by
  constructor
  · intro h x
    simpa only [h, Equiv.Perm.smul_def] using Finset.smul_mem_smul_finset_iff w (b := x) (s := s)
  · intro h
    ext z
    obtain ⟨x, rfl⟩ := w.surjective z
    exact (Finset.smul_mem_smul_finset_iff w).trans (h x).symm

lemma exists_perm_smul_eq (s t : Finset X) (h : s.card = t.card) :
    ∃ w : Equiv.Perm X, w • s = t := by
  classical
  let e : s ≃ t := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  ext x
  constructor
  · rintro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_smul_finset.mp hx
    exact e.extendSubtype_mem a ha
  · intro hx
    refine Finset.mem_smul_finset.mpr ⟨e.symm ⟨x, hx⟩, (e.symm ⟨x, hx⟩).property, ?_⟩
    change e.extendSubtype _ = x
    rw [e.extendSubtype_apply_of_mem]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

local instance (s : Finset X) : Fintype (MulAction.stabilizer (Equiv.Perm X) s) :=
  Fintype.ofFinite _

/-- Restricting a set-stabilizing permutation to the set and its complement. -/
def stabilizerEquiv (s : Finset X) :
    MulAction.stabilizer (Equiv.Perm X) s ≃*
      (Equiv.Perm s × Equiv.Perm {x : X // x ∉ s}) where
  toFun w :=
    (w.val.subtypePerm ((perm_stabilizes_iff s w.val).mp w.property),
     w.val.subtypePerm (fun x => not_congr ((perm_stabilizes_iff s w.val).mp w.property x)))
  invFun v := ⟨v.1.subtypeCongr v.2, (perm_stabilizes_iff s _).mpr (by
    intro x
    by_cases hx : x ∈ s
    · simp only [Equiv.Perm.subtypeCongr.left_apply _ _ hx]
      exact iff_of_true (v.1 ⟨x,hx⟩).property hx
    · simp only [Equiv.Perm.subtypeCongr.right_apply _ _ hx]
      exact iff_of_false (v.2 ⟨x,hx⟩).property hx)⟩
  left_inv w := by
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  right_inv v := by
    apply Prod.ext <;> ext x <;> simp
  map_mul' v w := by
    apply Prod.ext <;> ext x <;> rfl

theorem stabilizer_card (s : Finset X) :
    Fintype.card (MulAction.stabilizer (Equiv.Perm X) s) =
      s.card.factorial * (Fintype.card X - s.card).factorial := by
  rw [Fintype.card_congr (stabilizerEquiv s).toEquiv, Fintype.card_prod]
  simp only [Fintype.card_perm, Fintype.card_coe, Fintype.card_subtype_compl]

end SingleBlock

variable {J : Type*} (n : J → ℕ)
abbrev Weyl := ∀ j, Equiv.Perm (Fin (n j))
abbrev Subsets := ∀ j, Finset (Fin (n j))
abbrev Allocations := ∀ j, Fin (n j + 1)

def allocation (T : Subsets n) : Allocations n := fun j =>
  ⟨(T j).card, Nat.lt_succ_of_le (by simpa using (T j).card_le_univ)⟩

def initialBlock {m : ℕ} (e : Fin (m+1)) : Finset (Fin m) :=
  Finset.univ.filter (fun x => x.val < e.val)

@[simp] lemma mem_initialBlock {m : ℕ} (e : Fin (m+1)) (x : Fin m) :
    x ∈ initialBlock e ↔ x.val < e.val := by simp [initialBlock]

def initialBlockEquiv {m : ℕ} (e : Fin (m+1)) : initialBlock e ≃ Fin e.val where
  toFun x := ⟨x.val.val, (mem_initialBlock e x.val).mp x.property⟩
  invFun x := ⟨⟨x.val, lt_of_lt_of_le x.isLt (Nat.le_of_lt_succ e.isLt)⟩,
    (mem_initialBlock _ _).mpr x.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma initialBlock_card {m : ℕ} (e : Fin (m+1)) : (initialBlock e).card = e.val := by
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr (initialBlockEquiv e)

def representative (e : Allocations n) : Subsets n := fun j => initialBlock (e j)

@[simp] theorem allocation_representative (e : Allocations n) :
    allocation n (representative n e) = e := by
  funext j
  apply Fin.ext
  exact initialBlock_card (e j)

@[simp] theorem allocation_smul (w : Weyl n) (T : Subsets n) :
    allocation n (w • T) = allocation n T := by
  funext j
  apply Fin.ext
  exact Finset.card_smul_finset (w j) (T j)

theorem transitive_allocation (T : Subsets n) :
    ∃ w : Weyl n, w • representative n (allocation n T) = T := by
  classical
  have h (j : J) := exists_perm_smul_eq (initialBlock (allocation n T j)) (T j)
    (initialBlock_card _)
  choose w hw using h
  exact ⟨w, funext hw⟩

/-- The product action stabilizer is the product of the actual block stabilizers. -/
def productStabilizerEquiv (T : Subsets n) :
    MulAction.stabilizer (Weyl n) T ≃*
      (∀ j, MulAction.stabilizer (Equiv.Perm (Fin (n j))) (T j)) where
  toFun w j := ⟨w.val j, congrFun w.property j⟩
  invFun v := ⟨fun j => (v j).val, funext (fun j => (v j).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable [Fintype J] [DecidableEq J]
local instance (T : Subsets n) : Fintype (MulAction.stabilizer (Weyl n) T) :=
  Fintype.ofFinite _

/-- The manuscript's literal `W_e` product. -/
abbrev AllocationStabilizer (e : Allocations n) :=
  ∀ j, Equiv.Perm (Fin (e j).val) × Equiv.Perm (Fin (n j - (e j).val))

/-- Actual blockwise stabilizer cardinality, with no orbit-size premise. -/
theorem product_stabilizer_card (T : Subsets n) :
    Fintype.card (MulAction.stabilizer (Weyl n) T) =
      ∏ j, (T j).card.factorial * (n j - (T j).card).factorial := by
  classical
  rw [Fintype.card_congr (productStabilizerEquiv n T).toEquiv, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  simpa using stabilizer_card (T j)

def initialComplementEquiv {m : ℕ} (e : Fin (m+1)) :
    {x : Fin m // x ∉ initialBlock e} ≃ Fin (m-e.val) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, initialBlock_card])

/-- The actual stabilizer is isomorphic to the displayed product `W_e`. -/
def allocationStabilizerEquiv (e : Allocations n) :
    MulAction.stabilizer (Weyl n) (representative n e) ≃* AllocationStabilizer n e :=
  (productStabilizerEquiv n (representative n e)).trans
    (MulEquiv.piCongrRight (fun j => (stabilizerEquiv (initialBlock (e j))).trans
      (MulEquiv.prodCongr (initialBlockEquiv (e j)).permCongrHom
        (initialComplementEquiv (e j)).permCongrHom)))

@[simp] theorem representative_stabilizer_card (e : Allocations n) :
    Fintype.card (MulAction.stabilizer (Weyl n) (representative n e)) =
      Fintype.card (AllocationStabilizer n e) := by
  classical
  rw [product_stabilizer_card]
  simp [representative, Fintype.card_pi, Fintype.card_prod,
    Fintype.card_perm]

end Feit.EnumeratedBlockAllocations
