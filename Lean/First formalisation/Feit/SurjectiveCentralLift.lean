import Feit.UniversalCentralCover
import Feit.PerfectCentralExtension

/-!
# Universal covers map onto perfect central extensions

A lift through a central extension has image whose product with the central
kernel is the entire target. Perfectness then forces that image to be the
entire target. In particular a universal central cover surjects onto every
perfect central cover of the same group. This is the universal-property step
in the component construction; existence of universal covers remains separate.
-/

namespace Feit

open scoped commutatorElement

variable {T E S : Type*} [Group T] [Group E] [Group S]

/-- Surjectivity modulo a central kernel gives an actual image-times-kernel
factorisation, without assuming that the image is normal. -/
theorem exists_image_mul_kernel (f : T →* E) (p : E →* S)
    (hsurj : Function.Surjective (p.comp f)) (e : E) :
    ∃ t : T, ∃ c : p.ker, e = f t * (c : E) := by
  obtain ⟨t, ht⟩ := hsurj (p e)
  have hc : (f t)⁻¹ * e ∈ p.ker := by
    change p ((f t)⁻¹ * e) = 1
    change p (f t) = p e at ht
    rw [map_mul, map_inv, ht, inv_mul_cancel]
  refine ⟨t, ⟨(f t)⁻¹ * e, hc⟩, ?_⟩
  simp

/-- A perfect group cannot have a proper subgroup supplemented by its center. -/
theorem surjective_of_surjective_comp_central [Group.IsPerfect E]
    (f : T →* E) (p : E →* S)
    (hsurj : Function.Surjective (p.comp f))
    (hcentral : p.ker ≤ Subgroup.center E) : Function.Surjective f := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← Group.IsPerfect.commutator_eq_top (G := E), commutator_def]
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨a, c, rfl⟩ := exists_image_mul_kernel f p hsurj x
  obtain ⟨b, d, rfl⟩ := exists_image_mul_kernel f p hsurj y
  rw [commutator_mul_central_factors (f a) (f b) (c : E) (d : E)
    (hcentral c.property) (hcentral d.property)]
  exact ⟨⁅a, b⁆, map_commutatorElement f a b⟩

namespace UniversalPerfectCentralCover

universe u
variable {T E S : Type u} [Group T] [Group E] [Group S]

/-- The universal map onto an actual perfect central extension is surjective. -/
theorem exists_surjective_lift (C : UniversalPerfectCentralCover T S)
    [Group.IsPerfect E] (p : E →* S) (hp : Function.Surjective p)
    (hcentral : p.ker ≤ Subgroup.center E) :
    ∃ f : T →* E, Function.Surjective f ∧ p.comp f = C.projection := by
  obtain ⟨f, hf, _⟩ := C.universal E p hp hcentral
  refine ⟨f, ?_, hf⟩
  apply surjective_of_surjective_comp_central f p _ hcentral
  rw [hf]
  exact C.surjective

end UniversalPerfectCentralCover
end Feit
