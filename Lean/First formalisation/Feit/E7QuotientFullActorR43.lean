import Feit.E7CoverFullStabilizerR43
import Feit.CentralQuotientMatchedPair

/-!
# Full quotient actor for the same descended matched pair

Current `e7_complete.tex`, final central-quotient paragraph (review W7).
The retained central-quotient constructor returns the actual conjugation
image on the normal image. Here that image is proved to be the entire
stabilizer of the descended character. Every quotient automorphism is lifted
through the specified universal cover; surjectivity of the OLD action then
gives an actual quotient ambient representative. No full-image conclusion is
an input, and no replacement coefficient representations are constructed.
-/

noncomputable section
namespace Feit.E7QuotientFullActorR43

open CyclotomicQuotientData MatchedQuotientGroups CentralQuotientMatchedPair

universe u
variable {Ω : Type u} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] [Group.IsPerfect N]
  {θ : OrdinaryIrreducibleCharacter N}
  (P : CyclotomicMatchedPairData N H θ θ.automorphismStabilizer)
  (W : Subgroup Ω) [W.Normal] (hW : W ≤ centralKernel θ)
  (C : UniversalPerfectCentralCover N (normalImage (N := N) W))
  (hprojection : ∀ n, C.projection n = imageMap (quotientMap W) N n)

include hprojection in
omit [Group.IsPerfect N] in
/-- The character used for descent is the same original inflation. -/
theorem original_character (n : N) :
    θ.character n = (descendedTheta P W hW).character (C.projection n) := by
  rw [hprojection]
  exact (theta_character_image P W (kernel_le_upper_representation P W hW) n).symm

include hprojection in
/-- The actual quotient ambient induces every automorphism stabilizing the
same descended character, and only those automorphisms. -/
theorem quotient_full_actor :
    conjugationImage (normalImage (N := N) W) =
      (descendedTheta P W hW).automorphismStabilizer := by
  ext a
  constructor
  · intro ha n
    exact (pair P W hW).theta_invariant ⟨a, ha⟩ n
  · intro ha
    have hlift : C.automorphismLift a ∈ θ.automorphismStabilizer :=
      (E7CoverFullStabilizerR43.lift_mem_stabilizer_iff C θ
        (descendedTheta P W hW) (original_character P W hW C hprojection) a).mpr ha
    obtain ⟨g, hg⟩ := P.action_surjective ⟨C.automorphismLift a, hlift⟩
    refine ⟨quotientMap W g, ?_⟩
    ext y
    obtain ⟨n, rfl⟩ := imageMap_surjective (quotientMap W) N y
    have hconj : (C.automorphismLift a n : Ω) = g * (n : Ω) * g⁻¹ := by
      simpa only [hg] using P.action_conjugation g n
    have hquot : imageMap (quotientMap W) N (C.automorphismLift a n) =
        a (imageMap (quotientMap W) N n) := by
      simpa only [hprojection] using C.automorphismLift_projection a n
    change quotientMap W g * quotientMap W (n : Ω) * (quotientMap W g)⁻¹ =
      (a (imageMap (quotientMap W) N n) : Ω ⧸ W)
    calc
      quotientMap W g * quotientMap W (n : Ω) * (quotientMap W g)⁻¹ =
          quotientMap W (g * (n : Ω) * g⁻¹) := by simp only [map_mul, map_inv]
      _ = quotientMap W (C.automorphismLift a n : Ω) := congrArg _ hconj.symm
      _ = (a (imageMap (quotientMap W) N n) : Ω ⧸ W) :=
        congrArg Subtype.val hquot

/-- The unchanged descended pair now has the manuscript's literal full actor. -/
def fullActorPair : CyclotomicMatchedPairData
    (normalImage (N := N) W) (lowerImage (H := H) W)
    (descendedTheta P W hW) (descendedTheta P W hW).automorphismStabilizer :=
  (quotient_full_actor P W hW C hprojection) ▸ pair P W hW

end Feit.E7QuotientFullActorR43
