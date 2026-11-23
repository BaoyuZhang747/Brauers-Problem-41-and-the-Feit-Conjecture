import Feit.E7D4OriginalFrobeniusCosetR51
import Mathlib.Tactic.Group

/-! For the actual graph-two extended Weyl group, every element lies in
W0 or W0*t. Conjugation on W0*t reduces to conjugation by W0 itself.
Thus ordinary twisted-torus conjugacy gives the full class input needed
by the zero-extension adapter. The actual W0, t and coset are source data;
no Weyl-group or algebraic-group classification is reconstructed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7D4OriginalCosetConjugacyR51

variable {W I : Type*} [Group W]

theorem original_conjugation_reduction (H : Subgroup W) (t : W)
    (hform : ∀ v : W, ∃ h : H, v = h ∨ v = (h : W) * t)
    (u : H) (v : W) :
    ∃ h : H, v * ((u : W) * t) * v⁻¹ =
      (h : W) * ((u : W) * t) * (h : W)⁻¹ := by
  obtain ⟨h, rfl | rfl⟩ := hform v
  · exact ⟨h, rfl⟩
  · refine ⟨h * u⁻¹, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

theorem original_full_coset_class (H : Subgroup W) (t : W) (S : Set W)
    (hform : ∀ v : W, ∃ h : H, v = h ∨ v = (h : W) * t)
    (hcoset : ∀ w : S, ∃ u : H, (w : W) = (u : W) * t)
    (projection : I → S → ℂ)
    (hclass : ∀ i (w : S) (h : H) (hc : (h : W) * w.val * (h : W)⁻¹ ∈ S),
      projection i ⟨(h : W) * w.val * (h : W)⁻¹, hc⟩ = projection i w)
    (i : I) (w : S) (v : W) (hc : v * w.val * v⁻¹ ∈ S) :
    projection i ⟨v * w.val * v⁻¹, hc⟩ = projection i w := by
  obtain ⟨u, hu⟩ := hcoset w
  obtain ⟨h, heq⟩ := original_conjugation_reduction H t hform u v
  have heq' : v * w.val * v⁻¹ = (h : W) * w.val * (h : W)⁻¹ := by
    simpa only [hu] using heq
  have hh : (h : W) * w.val * (h : W)⁻¹ ∈ S := heq' ▸ hc
  calc
    projection i ⟨v * w.val * v⁻¹, hc⟩ =
        projection i ⟨(h : W) * w.val * (h : W)⁻¹, hh⟩ :=
      congrArg (projection i) (Subtype.ext heq')
    _ = projection i w := hclass i w h hh

set_option pp.maxSteps 20000 in
#check original_conjugation_reduction
set_option pp.maxSteps 20000 in
#check original_full_coset_class
end Feit.E7D4OriginalCosetConjugacyR51
