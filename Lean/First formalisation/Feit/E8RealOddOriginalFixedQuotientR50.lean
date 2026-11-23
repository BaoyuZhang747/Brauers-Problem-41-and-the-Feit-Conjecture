import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker

/-! The fixed normalizer in the original real-odd construction maps onto
the SAME geometric component quotient. The only lifting input is the Lang
map on the connected kernel. This does not choose a section or assert that
the finite extension splits. Original algebraic/Frobenius applicability is
separate from this group calculation. -/

noncomputable section
namespace Feit.E8RealOddOriginalFixedQuotientR50

variable {N A : Type*} [Group N] [Group A]

def fixed (F : N →* N) : Subgroup N :=
  F.eqLocus (MonoidHom.id N)

def fixedProjection (q : N →* A) (F : N →* N) : fixed F →* A :=
  q.comp (fixed F).subtype

@[simp] theorem fixedProjection_apply (q : N →* A) (F : N →* N)
    (x : fixed F) : fixedProjection q F x = q x.val := rfl

theorem fixedProjection_kernel (q : N →* A) (F : N →* N)
    (X : Subgroup N) (hkernel : q.ker = X) :
    (fixedProjection q F).ker = X.subgroupOf (fixed F) := by
  ext x
  change q x.val = 1 ↔ x.val ∈ X
  rw [← hkernel]
  rfl

/-- Correct an arbitrary lift in its original quotient coset using Lang
on X. Neither centrality of X nor an order-preserving lift is needed. -/
theorem original_fixed_projection_surjective (q : N →* A) (F : N →* N)
    (X : Subgroup N) (hkernel : q.ker = X)
    (hq : Function.Surjective q) (hF : ∀ x, q (F x) = q x)
    (hLang : ∀ t : N, t ∈ X → ∃ b : N, b ∈ X ∧ b⁻¹ * F b = t) :
    Function.Surjective (fixedProjection q F) := by
  intro a
  obtain ⟨g, hg⟩ := hq a
  have hdefect : g⁻¹ * F g ∈ X := by
    rw [← hkernel]
    change q (g⁻¹ * F g) = 1
    rw [map_mul, map_inv, hF, inv_mul_cancel]
  obtain ⟨b, hb, hLangb⟩ := hLang (g⁻¹ * F g) hdefect
  have hFg : F g = g * (b⁻¹ * F b) := by
    rw [hLangb, mul_inv_cancel_left]
  have hfixed : F (g * b⁻¹) = g * b⁻¹ := by
    rw [map_mul, map_inv, hFg]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hqb : q b = 1 := by
    change b ∈ q.ker
    rw [hkernel]
    exact hb
  refine ⟨⟨g * b⁻¹, hfixed⟩, ?_⟩
  change q (g * b⁻¹) = a
  rw [map_mul, map_inv, hqb, inv_one, mul_one, hg]

def originalFixedQuotientEquiv (q : N →* A) (F : N →* N)
    (X : Subgroup N) (hkernel : q.ker = X)
    (hq : Function.Surjective q) (hF : ∀ x, q (F x) = q x)
    (hLang : ∀ t : N, t ∈ X → ∃ b : N, b ∈ X ∧ b⁻¹ * F b = t) :
    (fixed F ⧸ (fixedProjection q F).ker) ≃* A :=
  QuotientGroup.quotientKerEquivOfSurjective (fixedProjection q F)
    (original_fixed_projection_surjective q F X hkernel hq hF hLang)

section AbelianQuotient
variable [IsMulCommutative A]

/-- Both inner twists F+ and F- act trivially on the same abelian
component quotient once the split Frobenius does. -/
theorem original_twisted_quotient_identity (q : N →* A) (F : N →* N)
    (hF : ∀ x, q (F x) = q x) (n x : N) :
    q (((MulAut.conj n).toMonoidHom.comp F) x) = q x := by
  change q (n * F x * n⁻¹) = q x
  rw [map_mul, map_mul, map_inv, hF]
  rw [mul_comm' (q n) (q x), mul_assoc, mul_inv_cancel, mul_one]

theorem original_twisted_fixed_quotient (q : N →* A) (F : N →* N)
    (X : Subgroup N) (hkernel : q.ker = X)
    (hq : Function.Surjective q) (hF : ∀ x, q (F x) = q x) (n : N)
    (hLang : ∀ t : N, t ∈ X → ∃ b : N, b ∈ X ∧
      b⁻¹ * (((MulAut.conj n).toMonoidHom.comp F) b) = t) :
    Function.Surjective (fixedProjection q ((MulAut.conj n).toMonoidHom.comp F)) ∧
      (fixedProjection q ((MulAut.conj n).toMonoidHom.comp F)).ker =
        X.subgroupOf (fixed ((MulAut.conj n).toMonoidHom.comp F)) := by
  exact ⟨original_fixed_projection_surjective q _ X hkernel hq
    (original_twisted_quotient_identity q F hF n) hLang,
    fixedProjection_kernel q _ X hkernel⟩

end AbelianQuotient

set_option pp.maxSteps 20000 in
#check fixed
set_option pp.maxSteps 20000 in
#check fixedProjection
set_option pp.maxSteps 20000 in
#check fixedProjection_apply
set_option pp.maxSteps 20000 in
#check fixedProjection_kernel
set_option pp.maxSteps 20000 in
#check original_fixed_projection_surjective
set_option pp.maxSteps 20000 in
#check originalFixedQuotientEquiv
set_option pp.maxSteps 20000 in
#check original_twisted_quotient_identity
set_option pp.maxSteps 20000 in
#check original_twisted_fixed_quotient

end Feit.E8RealOddOriginalFixedQuotientR50
