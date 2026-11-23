import Feit.CharacterExtensionQuotientComparison
import Feit.E7MixedQuotientCocycleR48

/-! The lower quotient model is transported through the canonical common
quotient of the SAME original supplement. Its cocycle is literally the
restriction of the upper cocycle, so the lower construction needs no
independent cocycle matching premise. -/
noncomputable section
namespace Feit.E7MixedOriginalCommonModelR49
open E7MixedQuotientCocycleR48

variable {A : Type*} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (hcover : N⊔H=⊤)
    (f : ℕ) (model : (A⧸N) ≃* C2 × Cf f)

def lowerModel : (H⧸N.subgroupOf H) ≃* C2 × Cf f :=
  (CharacterExtensions.commonQuotientEquiv N H hcover).trans model

theorem lowerModel_mk (x : H) :
    lowerModel N H hcover f model (QuotientGroup.mk' (N.subgroupOf H) x)=
      model (QuotientGroup.mk' N x.val) := rfl

theorem original_cocycle_restriction
    {Z : Type*} [CommGroup Z] (hf : 2∣f) (s : Z) (hs : s^2=1) (x y : H) :
    originalCocycle f hf (lowerModel N H hcover f model) s hs
      (QuotientGroup.mk' (N.subgroupOf H) x) (QuotientGroup.mk' (N.subgroupOf H) y)=
    originalCocycle f hf model s hs (QuotientGroup.mk' N x.val) (QuotientGroup.mk' N y.val) := rfl

theorem original_lower_factor_on_common_quotient
    {Z K : Type*} [CommGroup Z] [CommGroup K]
    (hf : 2∣f) (s : Z) (hs : s^2=1) (iota : Z→*K) (Q : H→K)
    (hQ : ∀ x y : H, Q x*Q y=
      iota (originalCocycle f hf (lowerModel N H hcover f model) s hs
        (QuotientGroup.mk' (N.subgroupOf H) x) (QuotientGroup.mk' (N.subgroupOf H) y))*Q (x*y)) :
    ∀ x y : H, Q x*Q y=
      iota (originalCocycle f hf model s hs
        (QuotientGroup.mk' N x.val) (QuotientGroup.mk' N y.val))*Q (x*y) := by
  intro x y
  rw [hQ,original_cocycle_restriction]

#check lowerModel
#check lowerModel_mk
#check original_cocycle_restriction
#check original_lower_factor_on_common_quotient
end Feit.E7MixedOriginalCommonModelR49
