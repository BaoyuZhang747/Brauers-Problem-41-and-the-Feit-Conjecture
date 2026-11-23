import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! A bijective restriction of a homomorphism supplies an actual complement
to its kernel, with literal multiplication as the semidirect-product map. -/
noncomputable section
namespace Feit.KernelComplementR23
open Subgroup
open scoped Pointwise

variable {G Q : Type*} [Group G] [Group Q]

theorem kernel_isComplement (f : G →* Q) (V : Subgroup G)
    (h : Function.Bijective (f.domRestrict V)) : f.ker.IsComplement' V := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · apply disjoint_def.mpr
    intro x hx hv
    have he : (⟨x, hv⟩ : V) = 1 := h.1 (by
      change f x = f 1
      rw [map_one]
      exact hx)
    exact congrArg (fun y : V => y.val) he
  · apply Set.eq_univ_iff_forall.mpr
    intro g
    obtain ⟨v, hv⟩ := h.2 (f g)
    refine ⟨g * (v : G)⁻¹, ?_, v, v.property, ?_⟩
    · change f (g * (v : G)⁻¹) = 1
      change f (v : G) = f g at hv
      rw [map_mul, map_inv, hv, mul_inv_cancel]
    · simp only [mul_assoc, inv_mul_cancel, mul_one]

end Feit.KernelComplementR23
