import Feit.CategoricalSkewAmbientActionR8
import Feit.F4ProductCycleR35

/-! Retain the manuscript's ORIGINAL split actor, including any kernel of
its action on B1. Its literal finite lift has period r+1, so its categorical
wrap is identity. No identification with the cyclic automorphism image is
required. The general categorical construction supplies the remaining
radical and positive-Frobenius clauses on this same original group. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.EvenDOriginalSplitWrapR43
universe v u
variable {Cat : Type u} [Category.{v} Cat] [HasFiniteLimits Cat]
  (G : Cat) {B : Type} [Group B] (H : Subgroup B) [H.Normal]
  (a : B) (K : H →* Aut G) (r : ℕ)

/-- The actual split complement power gives the identity INSIDE H, even if
its action on H has a kernel. -/
theorem power_element_one
    (horder : orderOf (QuotientGroup.mk' H a) = r + 1) (hperiod : a^(r+1) = 1) :
    CyclicQuotientActionExtension.powerElement H a = 1 := by
  apply Subtype.ext
  change a ^ orderOf (QuotientGroup.mk' H a) = 1
  rw [horder, hperiod]

theorem original_wrap_identity
    (horder : orderOf (QuotientGroup.mk' H a) = r + 1) (hperiod : a^(r+1) = 1) :
    K (CyclicQuotientActionExtension.powerElement H a) = 1 := by
  rw [power_element_one H a r horder hperiod, map_one]

/-- The constructed categorical actor is still defined on the full original
B. Only its generator operator is identified with the pure coordinate cycle. -/
theorem original_generator_is_pure_cycle
    (horder : orderOf (QuotientGroup.mk' H a) = r + 1)
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤) (hperiod : a^(r+1) = 1) :
    CategoricalSkewAmbientActionR8.ambientAction G H a K r horder hgen a =
      F4ProductCycleR35.cycle G r := by
  rw [CategoricalSkewAmbientActionR8.ambient_generator,
    original_wrap_identity G H a K r horder hperiod]
  rfl

end Feit.EvenDOriginalSplitWrapR43
