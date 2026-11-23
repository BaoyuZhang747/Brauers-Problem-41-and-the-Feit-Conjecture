import Feit.CyclicNormCarrier
import Mathlib.GroupTheory.Complement

/-! The actual cyclic quotient generator and its order from an internal complement. -/

noncomputable section
namespace Feit.CyclicNormCarrier
variable {A : Type*} [Group A] (N : Subgroup A) [N.Normal] (φ : A)
  (hcomp : N.IsComplement' (Subgroup.zpowers φ))

def cyclicComplementQuotientEquiv : Subgroup.zpowers φ ≃* A ⧸ N :=
  hcomp.symm.QuotientMulEquiv.symm

@[simp] theorem cyclicComplementQuotientEquiv_apply (x : Subgroup.zpowers φ) :
    cyclicComplementQuotientEquiv N φ hcomp x = QuotientGroup.mk' N (x : A) := rfl

include hcomp in
theorem split_quotient_generator : Subgroup.zpowers (QuotientGroup.mk' N φ) = ⊤ := by
  apply top_unique
  intro q _
  obtain ⟨x, rfl⟩ := (cyclicComplementQuotientEquiv N φ hcomp).surjective q
  obtain ⟨k, hk⟩ := x.property
  refine ⟨k, ?_⟩
  change QuotientGroup.mk' N φ ^ k = QuotientGroup.mk' N (x : A)
  change φ ^ k = (x : A) at hk
  rw [← map_zpow, hk]

include hcomp in
theorem split_quotient_order : orderOf (QuotientGroup.mk' N φ) = orderOf φ := by
  let x : Subgroup.zpowers φ := ⟨φ, Subgroup.mem_zpowers φ⟩
  have he := orderOf_injective (cyclicComplementQuotientEquiv N φ hcomp).toMonoidHom
    (cyclicComplementQuotientEquiv N φ hcomp).injective x
  have hx := orderOf_injective (Subgroup.zpowers φ).subtype Subtype.val_injective x
  exact he.trans hx.symm

include hcomp in
theorem period_eq_of_same_quotient (h : A)
    (hh : QuotientGroup.mk' N h = QuotientGroup.mk' N φ) : period N h = orderOf φ := by
  change orderOf (QuotientGroup.mk' N h) = orderOf φ
  rw [hh, split_quotient_order N φ hcomp]

end Feit.CyclicNormCarrier
