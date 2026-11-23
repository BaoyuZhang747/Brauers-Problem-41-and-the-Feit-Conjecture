import Feit.FinitePairedWordGroupsR7
import Feit.BKNTInductiveCondition

/-! The actual corrected finite action preserves the literal rational subgroup
M.comap j. The field and graph generators are the SAME generators of B0. -/
noncomputable section
namespace Feit.FinitePairedSubgroupActionsR7
open EmbeddedAutomorphismPairsR7 FinitePairedExtensionR7 FinitePairedWordGroupsR7
variable {G H : Type*} [Group G] [Group H] (j : H→*G)

theorem corrected_mem (M : Subgroup G) (a : pairs j) (v : H)
    (ha : ∀x,(MulAut.conj (j v)*algebraic j a) x∈M ↔ x∈M) :
    MulAut.conj v*finiteAction j a∈BKNT.subgroupAutomorphisms (M.comap j) := by
  intro x
  change j ((MulAut.conj v*finiteAction j a) x)∈M ↔ j x∈M
  rw [←action_element,action_square]
  exact ha (j x)

theorem inner_le (M : Subgroup G) :
    inner j M≤BKNT.subgroupAutomorphisms (M.comap j) := by
  rintro a ⟨v,hv,rfl⟩ x
  change v*x*v⁻¹∈M.comap j ↔ x∈M.comap j
  exact (Subgroup.mem_normalizer_iff.mp ((M.comap j).le_normalizer hv) x).symm

theorem B0_le (M : Subgroup G) (a t : pairs j) (v w : H)
    (ha : ∀x,(MulAut.conj (j v)*algebraic j a) x∈M ↔ x∈M)
    (ht : ∀x,(MulAut.conj (j w)*algebraic j t) x∈M ↔ x∈M) :
    B0 j M a t v w≤BKNT.subgroupAutomorphisms (M.comap j) := by
  exact sup_le (sup_le (inner_le j M)
    (Subgroup.zpowers_le.mpr (corrected_mem j M t w ht)))
    (Subgroup.zpowers_le.mpr (corrected_mem j M a v ha))

theorem B0_preserves (M : Subgroup G) (a t : pairs j) (v w : H)
    (ha : ∀x,(MulAut.conj (j v)*algebraic j a) x∈M ↔ x∈M)
    (ht : ∀x,(MulAut.conj (j w)*algebraic j t) x∈M ↔ x∈M)
    (b : B0 j M a t v w) (x : H) :
    b.val x∈M.comap j ↔ x∈M.comap j := B0_le j M a t v w ha ht b.property x

end Feit.FinitePairedSubgroupActionsR7
