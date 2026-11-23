import Feit.E7CoverFullStabilizerR43
import Feit.UniversalPullbackMatchedPair
import Feit.CyclotomicMatchedRealization

/-!
# The connected-involution pair on the same E7 universal-cover character

Current `e7_complete.tex`, connected A1D6 case (review W8).
The existing quotient-character pair is pulled back by the retained actual
semidirect construction. The result is identified with the prescribed
inflated character and its full automorphism stabilizer. This closes the
actor/character connection; it does not assert the underlying84-character
branch classification or assume a pair on the cover.
-/

noncomputable section
namespace Feit.E7ConnectedCoverRealizationR43

open UniversalSemidirectPullback UniversalPullbackMatchedPair

universe u
variable {Ω U : Type u} [Group Ω] [Finite Ω] [Group U] [Finite U]
  {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}

/-- Surjectivity and literal conjugation identify a pair's complete old image. -/
theorem original_action_image (P : CyclotomicMatchedPairData N H θ A) :
    conjugationImage N = A := by
  have haction (g : Ω) : conjugationAction N g = (P.action g : MulAut N) := by
    ext n
    exact (P.action_conjugation g n).symm
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    rw [haction]
    exact (P.action g).property
  · intro ha
    obtain ⟨g, hg⟩ := P.action_surjective ⟨a, ha⟩
    refine ⟨g, ?_⟩
    rw [haction, hg]

variable (C : UniversalPerfectCentralCover U N)
  (hN : Subgroup.center N = ⊥)
  (P : CyclotomicMatchedPairData N H θ θ.automorphismStabilizer)
  (χ : OrdinaryIrreducibleCharacter U)
  (hchar : ∀ u, χ.character u = θ.character (C.projection u))

include P hN hchar in
/-- The constructed cover ambient induces exactly the prescribed full stabilizer. -/
theorem cover_action_image :
    (conjugationImage (normalSubgroup N C)).map
      (MulAut.congr (normalEquiv N C).symm).toMonoidHom =
        χ.automorphismStabilizer := by
  rw [conjugationImage_transport, original_action_image P]
  exact E7CoverFullStabilizerR43.stabilizer_map_lift C hN χ θ hchar

/-- The same pullback representations realize the original inflated character
with its whole automorphism stabilizer. No cover pair is an input. -/
def fullStabilizerRealization :
    CyclotomicMatchedPairRealization U χ χ.automorphismStabilizer :=
  (ofCover N H C P).realizationOfUpperTrace χ χ.automorphismStabilizer
    (normalEquiv N C).symm (by
      intro n
      obtain ⟨u, rfl⟩ := (normalEquiv N C).surjective n
      rw [(normalEquiv N C).symm_apply_apply]
      calc
        ((ofCover N H C P).upper.character (normalEquiv N C u : Ambient N C) : ℂ) =
            (theta N C (θ := θ)).character (normalEquiv N C u) :=
          (ofCover N H C P).upper_affords _
        _ = θ.character (C.projection u) := theta_character N C u
        _ = χ.character u := (hchar u).symm)
    (cover_action_image C hN P χ hchar)

end Feit.E7ConnectedCoverRealizationR43
