import Feit.E6O8OriginalKernelCoordinatesR44

/-! Original O8 field quotient and nonsplit power, e6_proper_levi.tex:421--434.
The cited field/graph structure says E/Gamma is cyclic. Its actual image
from H, not an assumed complement, gives the cyclic quotient H/H1.
The literal power of a chosen quotient generator has graph coordinate
in Gamma; this licenses the graph term in the twisted Frobenius root.
No claim is made that a itself has the quotient's order or that a^r=1. -/

noncomputable section
set_option Elab.async false
namespace Feit.E6O8ActualFieldQuotientR44
open E6O8OriginalKernelCoordinatesR44

variable {V E : Type*} [Group V] [Group E] (rho : E →* MulAut V)
  (Gamma : Subgroup E) [Gamma.Normal] (H : Subgroup (V ⋊[rho] E))

/-- First isomorphism theorem on the actual field projection. -/
theorem quotient_cyclic [IsCyclic (E ⧸ Gamma)] : IsCyclic (H ⧸ kernel rho Gamma H) := by
  apply isCyclic_of_injective (QuotientGroup.quotientKerEquivRange
    (fieldProjection rho Gamma H)).toMonoidHom
  exact (QuotientGroup.quotientKerEquivRange (fieldProjection rho Gamma H)).injective

/-- Choose a lift of a quotient generator, without splitting the supplement. -/
theorem exists_skew_generator [Finite H] [IsCyclic (E ⧸ Gamma)] :
    ∃ a : H, ∃ r : ℕ,
      orderOf (QuotientGroup.mk' (kernel rho Gamma H) a) = r + 1 ∧
      Subgroup.zpowers (QuotientGroup.mk' (kernel rho Gamma H) a) = ⊤ := by
  letI := quotient_cyclic rho Gamma H
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp
    (inferInstance : IsCyclic (H ⧸ kernel rho Gamma H))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (kernel rho Gamma H) x
  refine ⟨a, orderOf (QuotientGroup.mk' (kernel rho Gamma H) a) - 1, ?_, hx⟩
  exact (Nat.sub_add_cancel (orderOf_pos _)).symm

/-- The same actual quotient power lies in the graph subgroup. Its regular
coordinate remains present in powerElement and is never set equal to one. -/
theorem power_right_mem (a : H) (r : ℕ)
    (horder : orderOf (QuotientGroup.mk' (kernel rho Gamma H) a) = r + 1) :
    a.val.right ^ (r + 1) ∈ Gamma := by
  have h := right_mem rho Gamma H
    (CyclicQuotientActionExtension.powerElement (kernel rho Gamma H) a)
  change (a ^ orderOf (QuotientGroup.mk' (kernel rho Gamma H) a)).val.right ∈ Gamma at h
  have he := map_pow (SemidirectProduct.rightHom.comp H.subtype) a
    (orderOf (QuotientGroup.mk' (kernel rho Gamma H) a))
  change (a ^ orderOf (QuotientGroup.mk' (kernel rho Gamma H) a)).val.right =
    a.val.right ^ orderOf (QuotientGroup.mk' (kernel rho Gamma H) a) at he
  rwa [he, horder] at h

end Feit.E6O8ActualFieldQuotientR44
