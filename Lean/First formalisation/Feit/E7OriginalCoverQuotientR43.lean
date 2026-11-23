import Feit.E7QuotientFullActorR43

/-!
# Full quotient actor from the original universal cover

Current `e7_complete.tex`, lines48-55. The universal cover of the actual
normal image is constructed from the original cover, using the retained
central-quotient universal-property theorem. Its projection dictionary is
definitional. Thus the final full-actor pair does not require a separately
assumed universal cover of the newly constructed quotient model.
-/

noncomputable section
namespace Feit.E7OriginalCoverQuotientR43

open CyclotomicQuotientData MatchedQuotientGroups CentralQuotientMatchedPair

universe u
variable {Ω S : Type u} [Group Ω] [Finite Ω] [Group S]
  {N H : Subgroup Ω} [N.Normal] [Group.IsPerfect N]
  {θ : OrdinaryIrreducibleCharacter N}
  (P : CyclotomicMatchedPairData N H θ θ.automorphismStabilizer)
  (W : Subgroup Ω) [W.Normal] (hW : W ≤ centralKernel θ)
  (C₀ : UniversalPerfectCentralCover N S)
  (hS : Subgroup.center S = ⊥)

include hW in
theorem normal_image_kernel_central :
    (imageMap (quotientMap W) N).ker ≤ Subgroup.center N := by
  rw [quotient_imageMap_ker]
  intro n hn
  change (n : Ω) ∈ W at hn
  obtain ⟨m, hm, he⟩ := hW hn
  have hmn : m = n := Subtype.ext he
  exact hmn ▸ hm.1

/-- The original universal property supplies the exact new quotient model. -/
def normalImageCover : UniversalPerfectCentralCover N (normalImage (N := N) W) :=
  C₀.overCentralQuotient hS (imageMap (quotientMap W) N)
    (imageMap_surjective _ _) (normal_image_kernel_central W hW)

@[simp] theorem normalImageCover_projection (n : N) :
    (normalImageCover W hW C₀ hS).projection n = imageMap (quotientMap W) N n := rfl

/-- W7 with its original cover input: unchanged quotient matrices and exact
full stabilizer of the descended original character. -/
def fullActorPair : CyclotomicMatchedPairData
    (normalImage (N := N) W) (lowerImage (H := H) W)
    (descendedTheta P W hW) (descendedTheta P W hW).automorphismStabilizer :=
  E7QuotientFullActorR43.fullActorPair P W hW
    (normalImageCover W hW C₀ hS) (normalImageCover_projection W hW C₀ hS)

end Feit.E7OriginalCoverQuotientR43
