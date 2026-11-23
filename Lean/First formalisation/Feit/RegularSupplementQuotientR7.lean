import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The literal quotient map of a supplementary subgroup. Source consumers
supply their derived matrix factorization; the resulting quotient equivalence
keeps the actual inclusion map on every element. -/
noncomputable section
namespace Feit.RegularSupplementQuotientR7
variable {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]

def projection : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype

theorem projection_ker : (projection N H).ker=N.subgroupOf H := by
  ext h
  exact QuotientGroup.eq_one_iff (N:=N) h.val

variable (hcover : ∀g : G,∃n : N,∃h : H,g=n.val*h.val)
include hcover

theorem projection_surjective : Function.Surjective (projection N H) := by
  intro x
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective N x
  obtain ⟨n,h,rfl⟩ := hcover g
  refine ⟨h,?_⟩
  have hn : QuotientGroup.mk' N n.val=1 := (QuotientGroup.eq_one_iff (N:=N) n.val).mpr n.property
  change QuotientGroup.mk' N h.val=QuotientGroup.mk' N (n.val*h.val)
  rw [map_mul,hn,one_mul]

noncomputable def quotientEquiv : H ⧸ N.subgroupOf H ≃* G ⧸ N :=
  (QuotientGroup.quotientMulEquivOfEq (projection_ker N H).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (projection N H)
      (projection_surjective N H hcover))

theorem quotientEquiv_mk (h : H) :
    quotientEquiv N H hcover (QuotientGroup.mk' (N.subgroupOf H) h)=
      QuotientGroup.mk' N h.val := rfl

end Feit.RegularSupplementQuotientR7
