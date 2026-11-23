import Feit.RadicalSumProductCompositionR14
import Mathlib.SetTheory.Cardinal.Finite

/-! Actual subgroup averages compose from unique product geometry.
Reversing the product uses inversion in W, not commutation of U and V.
No normalized gallery or intertwining identity is an input. -/
noncomputable section
open scoped BigOperators Classical
namespace Feit.RadicalAverageProductCompositionR14
open RadicalSumProductCompositionR14

variable {G : Type*} [Group G]
variable (U V W : Subgroup G) (hUW : U ≤ W) (hVW : V ≤ W)

include hUW hVW in
theorem card_product (hUV : U ⊓ V = ⊥)
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    Nat.card W = Nat.card U * Nat.card V := by
  simpa only [Nat.card_prod] using
    (Nat.card_eq_of_bijective (productMap U V W hUW hVW)
      (productMap_bijective U V W hUW hVW hUV hfactor)).symm

theorem factor_reverse
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    ∀ w : W, ∃ v : V, ∃ u : U, (w : G) = (v : G) * (u : G) := by
  intro w
  obtain ⟨u, v, h⟩ := hfactor (w⁻¹)
  refine ⟨v⁻¹, u⁻¹, ?_⟩
  simpa only [Subgroup.coe_inv, inv_inv, mul_inv_rev] using
    congrArg (fun z : G => z⁻¹) h

section Average
variable {K M : Type*} [Field K] [Fintype G] [AddCommGroup M] [Module K M]

local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

def average (H : Subgroup G) : Module.End K (G → M) :=
  (Nat.card H : K)⁻¹ • RadicalSemilinearReturnR13.radical (K := K) H

theorem average_apply (H : Subgroup G) (f : G → M) (x : G) :
    average (K := K) H f x = (Nat.card H : K)⁻¹ • ∑ u : H, f ((u : G)⁻¹ * x) := rfl

include hUW hVW in
theorem average_comp (hUV : U ⊓ V = ⊥)
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    (average (K := K) (M := M) U).comp (average (K := K) V) =
      average (K := K) W := by
  have hcard : (Nat.card W : K)⁻¹ = (Nat.card U : K)⁻¹ * (Nat.card V : K)⁻¹ := by
    rw [card_product U V W hUW hVW hUV hfactor, Nat.cast_mul, mul_inv_rev, mul_comm]
  unfold average
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    radical_comp U V W hUW hVW hUV hfactor, hcard]

include hUW hVW in
theorem average_comp_reverse (hUV : U ⊓ V = ⊥)
    (hfactor : ∀ w : W, ∃ u : U, ∃ v : V, (w : G) = (u : G) * (v : G)) :
    (average (K := K) (M := M) V).comp (average (K := K) U) =
      average (K := K) W :=
  average_comp V U W hVW hUW (by simpa only [inf_comm] using hUV)
    (factor_reverse U V W hfactor)

end Average
end Feit.RadicalAverageProductCompositionR14
