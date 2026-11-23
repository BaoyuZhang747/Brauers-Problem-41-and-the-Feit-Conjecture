import Feit.E7MixedUpperLinearizationR49
import Feit.CocycleCoverGeometryR2

/-! The same original mixed-factor cover retains its literal normal embedding.
Its transported automorphism image is the image of the original I action,
not an assertion that this image is all Aut(S). Original action faithfulness
identifies the normal centralizer with the concrete central C2 inclusion.
All central-cover group and action theory is reused from the retained APIs. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalCoverGeometryR49
open E7MixedQuotientCocycleR48 E7MixedUpperLinearizationR49
open CentralCocycleExtension

variable {I : Type*} [Group I] (N : Subgroup I) [N.Normal]
  (f : ℕ) (hf : 2 ∣ f) (model : (I ⧸ N) ≃* C2 × Cf f)

local notation "alpha" => finiteCocycle N f hf model

/-- Literal projection to the original I on the SAME finite cocycle cover. -/
theorem original_projection_surjective : Function.Surjective (projection N alpha) :=
  projection_surjective N alpha

/-- No quotient or relabelling of the original normal group is introduced. -/
theorem original_normal_coordinates (n : N) :
    projection N alpha (normalInclusion N alpha n) = (n : I) := rfl

/-- The concrete coefficient C2 is embedded injectively in the cover. -/
theorem original_central_injective : Function.Injective (centralInclusion N alpha) := by
  intro z w h
  exact congrArg Extension.scalar h

/-- The same central C2 is exactly the kernel of the projection to I. -/
theorem original_projection_kernel :
    (projection N alpha).ker = (centralInclusion N alpha).range := by
  ext x
  constructor
  · intro hx
    change x.base = 1 at hx
    refine ⟨x.scalar, ?_⟩
    apply Extension.ext
    · rfl
    · exact hx.symm
  · rintro ⟨z, rfl⟩
    rfl

/-- This is precisely the original image mathcal I in the manuscript. -/
theorem original_action_image :
    (conjugationImage (normal N alpha)).map
      (MulAut.congr (normalEquiv N alpha).symm).toMonoidHom = conjugationImage N :=
  CocycleCoverGeometryR2.transported_action_image N alpha

/-- Faithfulness of the original I action gives the asserted concrete centralizer. -/
theorem original_centralizer
    (hfaithful : Function.Injective (conjugationAction N)) :
    Subgroup.centralizer (normal N alpha : Set (Extension N alpha)) =
      (centralInclusion N alpha).range := by
  have hN : Subgroup.centralizer (N : Set I) = ⊥ := by
    rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
    exact hfaithful
  rw [centralizer_normal, hN]
  change (projection N alpha).ker = _
  exact original_projection_kernel N f hf model

/-- The centralizer is central in the SAME cover, with no further quotient. -/
theorem original_centralizer_central
    (hfaithful : Function.Injective (conjugationAction N)) :
    Subgroup.centralizer (normal N alpha : Set (Extension N alpha)) ≤
      Subgroup.center (Extension N alpha) := by
  rw [original_centralizer N f hf model hfaithful, ← original_projection_kernel N f hf model]
  exact projection_kernel_central N alpha

set_option pp.maxSteps 20000 in
#check original_action_image
set_option pp.maxSteps 20000 in
#check original_centralizer
end Feit.E7MixedOriginalCoverGeometryR49
