import Feit.InvariantPairActionR13
import Feit.OuterActions

/-! The two-label action is constructed from conjugation by the original H.
The original intersection L and full ambient centralizer act trivially on
the labels, derived from radical normality and actual conjugation. -/
noncomputable section
namespace Feit.OriginalParabolicPairActionR13

variable {A : Type*} [Group A] (N H : Subgroup A) [N.Normal]

def action : H →* MulAut N := (conjugationAction N).comp H.subtype

theorem action_levi (l : H.subgroupOf N) :
    action N H ⟨((l : N) : A), l.property⟩ = MulAut.conj (l : N) := by
  apply MulEquiv.ext
  intro n
  apply Subtype.ext
  rfl

theorem action_centralizer (c : H) (hc : (c : A) ∈ Subgroup.centralizer N) :
    action N H c = 1 := by
  change conjugationAction N (c : A) = 1
  have hk : (c : A) ∈ (conjugationAction N).ker := by
    rw [conjugationAction_ker]
    exact hc
  exact hk

theorem exists_pair_action (P Q U W : Subgroup N)
    (hLP : H.subgroupOf N ≤ P) (hUP : U ≤ P) [(U.subgroupOf P).Normal]
    (hp : ∀ h : H,
      (P.map (action N H h).toMonoidHom = P ∧ U.map (action N H h).toMonoidHom = U ∧
        Q.map (action N H h).toMonoidHom = Q ∧ W.map (action N H h).toMonoidHom = W) ∨
      (P.map (action N H h).toMonoidHom = Q ∧ U.map (action N H h).toMonoidHom = W ∧
        Q.map (action N H h).toMonoidHom = P ∧ W.map (action N H h).toMonoidHom = U)) :
    ∃ s : H →* Equiv.Perm Bool,
      (∀ h, P.map (action N H h).toMonoidHom = if s h false then Q else P) ∧
      (∀ h, U.map (action N H h).toMonoidHom = if s h false then W else U) ∧
      (∀ l : H.subgroupOf N, s ⟨((l : N) : A), l.property⟩ = 1) ∧
      (∀ c : H, (c : A) ∈ Subgroup.centralizer N → s c = 1) := by
  obtain ⟨s, hP, hU, hfix⟩ :=
    InvariantPairActionR13.exists_subgroup_action (action N H) P Q U W hp
  refine ⟨s, hP, hU, ?_, ?_⟩
  · intro l
    apply hfix
    · rw [action_levi]
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mp (P.le_normalizer (hLP l.property))
    · rw [action_levi]
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mp
        ((Subgroup.le_normalizer_of_normal_subgroupOf hUP) (hLP l.property))
  · intro c hc
    have ha := action_centralizer N H c hc
    apply hfix
    · rw [ha]
      change P.map (MonoidHom.id N) = P
      exact Subgroup.map_id P
    · rw [ha]
      change U.map (MonoidHom.id N) = U
      exact Subgroup.map_id U

end Feit.OriginalParabolicPairActionR13
