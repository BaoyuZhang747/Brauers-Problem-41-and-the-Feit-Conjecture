import Feit.RegularScalarKernelR8

/-! The same scalar kernel is the whole regular-group center, and its
intersection with the actual determinant-one image is the image of the
whole original SL/SU center. No odd-characteristic restriction is used. -/
noncomputable section
open scoped Classical
namespace Feit.RegularCenterIntersectionR8
open Matrix

section General
variable {N G : Type*} [Group N] [Group G]
  (q : N→*G) (hq : Function.Injective q) (a : G→*MulAut N)
  (hs : ∀g x,q (a g x)=g*q x*g⁻¹)

include q hq hs in
theorem center_le_kernel : Subgroup.center G≤a.ker := by
  intro g hg
  change a g=1
  apply MulEquiv.ext
  intro x
  apply hq
  rw [hs,←Subgroup.mem_center_iff.mp hg (q x),mul_inv_cancel_right]
  rfl

include hq hs in
theorem kernel_comap : a.ker.comap q=Subgroup.center N := by
  ext z
  constructor
  · intro hz
    have hz' : a (q z)=1 := hz
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply hq
    rw [map_mul,map_mul]
    have he := hs (q z) x
    rw [hz'] at he
    exact ((mul_inv_eq_iff_eq_mul).mp he.symm).symm
  · intro hz
    change a (q z)=1
    apply MulEquiv.ext
    intro x
    apply hq
    rw [hs,←map_mul,←Subgroup.mem_center_iff.mp hz x,map_mul,mul_inv_cancel_right]
    rfl

include hq hs in
theorem center_image : (Subgroup.center N).map q=a.ker ⊓ q.range := by
  ext g
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨show q z∈a.ker from (by change z∈a.ker.comap q; rw [kernel_comap q hq a hs]; exact hz),⟨z,rfl⟩⟩
  · rintro ⟨hg,z,rfl⟩
    refine ⟨z,?_,rfl⟩
    rw [←kernel_comap q hq a hs]
    exact hg
end General

namespace Linear
variable (F : Type) [Field F] (n : ℕ)

theorem center_eq (hn : 0<n) : Subgroup.center (GeneralLinearGroup (Fin n) F)=
    (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F).range := by
  apply le_antisymm
  · rw [←RegularScalarKernelR8.Linear.kernel_eq F n hn]
    exact center_le_kernel SpecialLinearGroup.toGL
      (RegularGroupConjugationR7.Linear.inclusion_injective F n)
      (RegularGroupConjugationR7.Linear.action F n)
      (RegularGroupConjugationR7.Linear.action_square F n)
  · rintro g ⟨z,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    exact (GeneralLinearGroup.scalar_commute z x).symm

theorem special_center_image (hn : 0<n) :
    (Subgroup.center (SpecialLinearGroup (Fin n) F)).map SpecialLinearGroup.toGL=
      (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F).range ⊓
        SpecialLinearGroup.toGL.range := by
  rw [←RegularScalarKernelR8.Linear.kernel_eq F n hn]
  exact center_image SpecialLinearGroup.toGL
    (RegularGroupConjugationR7.Linear.inclusion_injective F n)
    (RegularGroupConjugationR7.Linear.action F n)
    (RegularGroupConjugationR7.Linear.action_square F n)
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)

theorem center_eq (hn : 3≤n) : Subgroup.center (standardGU F K hquad n)=
    (RegularScalarKernelR8.Unitary.scalar F K hquad n).range := by
  apply le_antisymm
  · rw [←RegularScalarKernelR8.Unitary.kernel_eq F K hquad n hn]
    exact center_le_kernel (toGU F K hquad n)
      (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
      (RegularGroupConjugationR7.Unitary.action F K hquad n)
      (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
  · rintro g ⟨z,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    exact (GeneralLinearGroup.scalar_commute z.val x.val).symm

theorem special_center_image (hn : 3≤n) :
    (Subgroup.center (standardSU F K hquad n)).map (toGU F K hquad n)=
      (RegularScalarKernelR8.Unitary.scalar F K hquad n).range ⊓ (toGU F K hquad n).range := by
  rw [←RegularScalarKernelR8.Unitary.kernel_eq F K hquad n hn]
  exact center_image (toGU F K hquad n)
    (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)
    (RegularGroupConjugationR7.Unitary.action F K hquad n)
    (RegularGroupConjugationR7.Unitary.action_square F K hquad n)
end Unitary
end Feit.RegularCenterIntersectionR8
