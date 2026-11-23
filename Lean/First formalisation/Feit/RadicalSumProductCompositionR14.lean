import Feit.RadicalSemilinearReturnR13
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Group

/-! Actual radical-sum composition from subgroup product geometry.
No operator composition or gallery identity is an input. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalSumProductCompositionR14

variable {G : Type*} [Group G]
variable (U V W : Subgroup G) (hUW : U ≤ W) (hVW : V ≤ W)

def productMap : U × V → W := fun p =>
  ⟨(p.1 : G) * (p.2 : G), W.mul_mem (hUW p.1.property) (hVW p.2.property)⟩

theorem productMap_bijective (hUV : U ⊓ V = ⊥)
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    Function.Bijective (productMap U V W hUW hVW) := by
  constructor
  · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ he
    have he' : (u₁ : G) * (v₁ : G) = (u₂ : G) * (v₂ : G) :=
      congrArg Subtype.val he
    have hcross : (u₂ : G)⁻¹ * (u₁ : G) = (v₂ : G) * (v₁ : G)⁻¹ := by
      calc
        _ = (u₂ : G)⁻¹ * ((u₁ : G) * (v₁ : G)) * (v₁ : G)⁻¹ := by group
        _ = (u₂ : G)⁻¹ * ((u₂ : G) * (v₂ : G)) * (v₁ : G)⁻¹ := by rw [he']
        _ = _ := by group
    have hcrossU : (u₂ : G)⁻¹ * (u₁ : G) ∈ U :=
      U.mul_mem (U.inv_mem u₂.property) u₁.property
    have hcrossV : (u₂ : G)⁻¹ * (u₁ : G) ∈ V := by
      rw [hcross]
      exact V.mul_mem v₂.property (V.inv_mem v₁.property)
    have hone : (u₂ : G)⁻¹ * (u₁ : G) = 1 := by
      apply Subgroup.mem_bot.mp
      rw [← hUV]
      exact ⟨hcrossU, hcrossV⟩
    have hu : (u₁ : G) = (u₂ : G) := (inv_mul_eq_one.mp hone).symm
    have hv : (v₁ : G) = (v₂ : G) :=
      mul_left_cancel (show (u₂ : G) * (v₁ : G) = (u₂ : G) * (v₂ : G) by
        simpa only [hu] using he')
    exact Prod.ext (Subtype.ext hu) (Subtype.ext hv)
  · intro w
    obtain ⟨u, v, hw⟩ := hfactor w
    exact ⟨(u, v), Subtype.ext hw.symm⟩

section Sum
variable {K M : Type*} [Field K] [Fintype G] [AddCommGroup M] [Module K M]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

include hUW hVW in
theorem radical_comp (hUV : U ⊓ V = ⊥)
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    (RadicalSemilinearReturnR13.radical (K := K) (V := M) U).comp
      (RadicalSemilinearReturnR13.radical (K := K) V) =
        RadicalSemilinearReturnR13.radical (K := K) W := by
  apply LinearMap.ext
  intro f
  funext x
  change (∑ u : U, ∑ v : V, f ((v : G)⁻¹ * ((u : G)⁻¹ * x))) =
    ∑ w : W, f ((w : G)⁻¹ * x)
  calc
    _ = ∑ p : U × V, f (((p.1 : G) * (p.2 : G))⁻¹ * x) := by
      rw [Fintype.sum_prod_type]
      simp only [mul_inv_rev, mul_assoc]
    _ = _ := Fintype.sum_bijective (productMap U V W hUW hVW)
      (productMap_bijective U V W hUW hVW hUV hfactor)
      (fun p : U × V => f (((p.1 : G) * (p.2 : G))⁻¹ * x))
      (fun w : W => f ((w : G)⁻¹ * x)) (fun _ => rfl)

end Sum
end Feit.RadicalSumProductCompositionR14
