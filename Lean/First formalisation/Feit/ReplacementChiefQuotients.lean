import Feit.ReplacementSectionEquiv
import Feit.ReplacementChiefGeometry

/-! The actual quotient of V by NC in the primitive reduction. The identity
K1 = NC and perfectness of the replacement chief section are proved from the
original section and the actual quotient correspondence before forming the
quotient equivalence. -/

noncomputable section
namespace Feit.ReplacementQuotients

open ReplacementChiefGeometry

variable {G A : Type*} [Group G] [Group A]
  (Z₀ : Subgroup G) [Z₀.Normal] (Z : Subgroup A) [Z.Normal]
  (e : A ⧸ Z ≃* G ⧸ Z₀) (L₀ : Subgroup G) [L₀.Normal] (hZL : Z₀ ≤ L₀)
  (V : Subgroup A) [V.Normal] (hVZ : V ⊔ Z = ⊤)
  [Group.IsPerfect (L₀ ⧸ Z₀.subgroupOf L₀)]

local notation "L" => correspondingSubgroup Z₀ Z e L₀

include hZL hVZ in
/-- The product NC, now literally as a subgroup of V, is the intersection
of the corresponding upper subgroup with V. -/
theorem chief_product_in_V :
    (derived V L).subgroupOf V ⊔ (C V Z).subgroupOf V = (L).subgroupOf V := by
  let := correspondingSection_perfect Z₀ Z e L₀
  rw [← Subgroup.subgroupOf_sup ((derived_le V L).trans inf_le_right) inf_le_left,
    derived_sup_C V Z L (kernel_le_corresponding Z₀ Z e L₀ hZL) hVZ]
  ext v
  exact and_iff_left v.property

/-- The exact nilpotent-outer-action domain, before taking the further
quotient by the full centralizer. No equality NC=K1 is supplied as input. -/
def chiefOuterDomainEquiv :
    V ⧸ ((derived V L).subgroupOf V ⊔ (C V Z).subgroupOf V) ≃* G ⧸ L₀ :=
  (QuotientGroup.quotientMulEquivOfEq (chief_product_in_V Z₀ Z e L₀ hZL V hVZ)).trans
    (replacementQuotientEquiv Z₀ Z e L₀ hZL V hVZ)

include hZL hVZ in
/-- Nilpotence is transported from the original quotient through the actual
constructed isomorphism, rather than being an action-side hypothesis. -/
theorem chiefOuterDomain_nilpotent [Group.IsNilpotent (G ⧸ L₀)] :
    Group.IsNilpotent (V ⧸ ((derived V L).subgroupOf V ⊔ (C V Z).subgroupOf V)) :=
  Group.nilpotent_of_mulEquiv (chiefOuterDomainEquiv Z₀ Z e L₀ hZL V hVZ).symm

end Feit.ReplacementQuotients
