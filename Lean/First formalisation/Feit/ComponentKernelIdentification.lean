import Feit.ComponentAmbientAction
import Feit.ComponentEmbeddedKernel

/-! The tuple-defined component kernel is exactly the kernel of the actual normal-base cover. -/
noncomputable section
namespace Feit.ComponentMatchedAssembly.Preparation
open PermutationWreathProduct ComponentQuotientIdentification

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  {C : UniversalPerfectCentralCover T S} {hna : ∃ x y : S, x*y ≠ y*x}
  {φ : N →* (Fin n → S)} {hc : φ.ker ≤ Subgroup.center N}
  {A : Subgroup (MulAut N)} {θ : OrdinaryIrreducibleCharacter N} {i₀ : Fin n}
  (D : Preparation C hna φ hc A θ i₀)

@[simp] theorem baseCover_on_tuple (x : Fin n → D.sourcePair.normal) :
    D.baseCover (baseSubgroupEquiv (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal x) =
      D.normalCover x := rfl

/-- Both definitions of the kernel are the same literal subgroup of the
ambient wreath group, not merely isomorphic abstract groups. -/
theorem embeddedKernel_eq_baseCover_kernel :
    D.embeddedKernel = D.baseCover.ker.map D.normalBase.subtype := by
  ext x
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨baseSubgroupEquiv (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal g, ?_, rfl⟩
    exact hg
  · rintro ⟨b, hb, rfl⟩
    refine ⟨(baseSubgroupEquiv (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal).symm b, ?_, ?_⟩
    · exact hb
    · exact congrArg Subtype.val
        ((baseSubgroupEquiv (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal).apply_symm_apply b)

variable [D.embeddedKernel.Normal]

instance quotientNormal_normal :
    (D.normalBase.map (QuotientGroup.mk' D.embeddedKernel)).Normal :=
  Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)

theorem quotient_normal_kernel :
    ((QuotientGroup.mk' D.embeddedKernel).subgroupMap D.normalBase).ker = D.baseCover.ker := by
  rw [D.normalBase.ker_subgroupMap, QuotientGroup.ker_mk', D.embeddedKernel_eq_baseCover_kernel]
  exact Subgroup.comap_map_eq_self_of_injective D.normalBase.subtype_injective D.baseCover.ker

/-- The actual normal subgroup of the constructed quotient is the original N. -/
def originalNormalEquiv : D.normalBase.map (QuotientGroup.mk' D.embeddedKernel) ≃* N :=
  imageEquiv D.normalBase (QuotientGroup.mk' D.embeddedKernel) D.baseCover D.baseCover_surjective
    D.quotient_normal_kernel

@[simp] theorem originalNormalEquiv_mk (b : D.normalBase) :
    D.originalNormalEquiv ((QuotientGroup.mk' D.embeddedKernel).subgroupMap D.normalBase b) =
      D.baseCover b :=
  imageEquiv_apply _ _ _ _ _ b

/-- The final original-action containment, with the actual kernel and no
extra equality-of-kernels assumption. -/
theorem original_action_le_actual_quotient_image :
    A ≤ (conjugationImage (D.normalBase.map (QuotientGroup.mk' D.embeddedKernel))).map
      (MulAut.congr D.originalNormalEquiv).toMonoidHom :=
  D.original_action_le_quotient_image (QuotientGroup.mk' D.embeddedKernel) D.quotient_normal_kernel

end Feit.ComponentMatchedAssembly.Preparation
