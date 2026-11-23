import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.RelSeries

/-! Explicit normal series with cyclic factors, the usual supersolvability
certificate. Equal adjacent terms are harmless and permitted. Every term
is normal in the original group, not merely in the next term. -/

noncomputable section
namespace Feit.ConductorWidth

variable {G : Type*} [Group G]

structure NormalCyclicStep (H L : Subgroup G) : Prop where
  le : H ≤ L
  normal_left : H.Normal
  normal_right : L.Normal
  cyclic_factor : letI := normal_left; IsCyclic (L ⧸ H.subgroupOf L)

def HasCyclicNormalSeries (G : Type*) [Group G] : Prop :=
  ∃ s : RelSeries {(H, L) : Subgroup G × Subgroup G | NormalCyclicStep H L},
    s.head = ⊥ ∧ s.last = ⊤

theorem normal_of_contains_commutator (H : Subgroup G) (hH : commutator G ≤ H) :
    H.Normal := by
  apply Subgroup.commutator_top_left_le_iff.mp
  exact (Subgroup.commutator_mono le_rfl le_top).trans hH

theorem cyclic_factor_adjoin (H : Subgroup G) [H.Normal] (g : G) :
    IsCyclic (↥(H ⊔ Subgroup.zpowers g) ⧸ H.subgroupOf (H ⊔ Subgroup.zpowers g)) := by
  let L := H ⊔ Subgroup.zpowers g
  let f : L →* G ⧸ H := (QuotientGroup.mk' H).comp L.subtype
  have hk : f.ker = H.subgroupOf L := by
    ext x
    exact QuotientGroup.eq_one_iff (x : G)
  have hr : f.range = Subgroup.zpowers (QuotientGroup.mk g : G ⧸ H) := by
    dsimp only [f]
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    change (H ⊔ Subgroup.zpowers g).map (QuotientGroup.mk' H) = _
    simp only [Subgroup.map_sup, QuotientGroup.map_mk'_self, MonoidHom.map_zpowers, bot_sup_eq]
    rfl
  letI : IsCyclic f.range := by rw [hr]; infer_instance
  have hc : IsCyclic (L ⧸ f.ker) := isCyclic_of_injective
    (QuotientGroup.quotientKerEquivRange f).toMonoidHom
    (QuotientGroup.quotientKerEquivRange f).injective
  letI := hc
  exact isCyclic_of_injective (QuotientGroup.quotientMulEquivOfEq hk.symm).toMonoidHom
    (QuotientGroup.quotientMulEquivOfEq hk.symm).injective

theorem normalCyclicStep_adjoin (H : Subgroup G) (hH : commutator G ≤ H) (g : G) :
    NormalCyclicStep H (H ⊔ Subgroup.zpowers g) := by
  letI := normal_of_contains_commutator H hH
  exact ⟨le_sup_left, inferInstance,
    normal_of_contains_commutator _ (hH.trans le_sup_left), cyclic_factor_adjoin H g⟩

theorem normalCyclicStep_bot (K : Subgroup G) [K.Normal] [IsCyclic K] :
    NormalCyclicStep ⊥ K := by
  refine ⟨bot_le, inferInstance, inferInstance, ?_⟩
  exact isCyclic_of_surjective (QuotientGroup.mk' ((⊥ : Subgroup G).subgroupOf K))
    (QuotientGroup.mk'_surjective _)

end Feit.ConductorWidth
