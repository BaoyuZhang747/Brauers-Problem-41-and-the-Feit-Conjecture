import Feit.B3MixedOriginalRootPairR51
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Properness of the actual mixed lower. The original root pair is
commutative, as is its central enlargement; the cited nonabelian ambient
group therefore cannot equal either lower. No group-order estimate or
new background classification proof is required. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalLowerProperR51

variable {G : Type*} [Group G]

theorem pair_commutative (u v : G) (huv : Commute u v) :
    IsMulCommutative (Subgroup.zpowers u ⊔ Subgroup.zpowers v : Subgroup G) := by
  have hs : ∀ x ∈ ({u} : Set G) ∪ {v}, ∀ y ∈ ({u} : Set G) ∪ {v}, x * y = y * x := by
    intro x hx y hy
    simp only [Set.mem_union, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact huv.eq
    · exact huv.eq.symm
    · rfl
  have he : Subgroup.closure (({u} : Set G) ∪ {v}) =
      Subgroup.zpowers u ⊔ Subgroup.zpowers v := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, ← Subgroup.zpowers_eq_closure]
  exact he ▸ Subgroup.isMulCommutative_closure hs

theorem central_enlargement_commutative (Z M : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) [IsMulCommutative M] :
    IsMulCommutative (Z ⊔ M : Subgroup G) := by
  have hs : ∀ x ∈ (Z : Set G) ∪ M, ∀ y ∈ (Z : Set G) ∪ M, x * y = y * x := by
    intro x hx y hy
    rcases hx with hx | hx
    · exact (Subgroup.mem_center_iff.mp (hZ hx) y).symm
    · rcases hy with hy | hy
      · exact Subgroup.mem_center_iff.mp (hZ hy) x
      · exact congrArg (fun m : M => (m : G)) (mul_comm' (⟨x, hx⟩ : M) ⟨y, hy⟩)
  have he : Subgroup.closure ((Z : Set G) ∪ M) = Z ⊔ M := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  exact he ▸ Subgroup.isMulCommutative_closure hs

theorem original_lower_proper (M : Subgroup G) [IsMulCommutative M]
    (hnoncomm : ¬ IsMulCommutative G) : M < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : x ∈ M := by rw [he]; exact Subgroup.mem_top x
  have hy : y ∈ M := by rw [he]; exact Subgroup.mem_top y
  exact congrArg (fun m : M => (m : G)) (mul_comm' (⟨x, hx⟩ : M) ⟨y, hy⟩)

theorem original_mixed_lower_proper (u v : G) (huv : Commute u v)
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G)
    (hnoncomm : ¬ IsMulCommutative G) :
    (Subgroup.zpowers u ⊔ Subgroup.zpowers v : Subgroup G) < ⊤ ∧
    (Z ⊔ (Subgroup.zpowers u ⊔ Subgroup.zpowers v) : Subgroup G) < ⊤ := by
  letI := pair_commutative u v huv
  letI := central_enlargement_commutative Z (Subgroup.zpowers u ⊔ Subgroup.zpowers v) hZ
  exact ⟨original_lower_proper _ hnoncomm, original_lower_proper _ hnoncomm⟩

end Feit.B3MixedOriginalLowerProperR51
