import Feit.E7ConnectedCoverRealizationR43

/-! The rational-parent/diagonal pair has its literal natural actor image.
The structural full natural automorphism action identifies that image with
the actual character stabilizer; universal pullback then realizes the SAME
inflated cover character with unchanged lower field. No cover pair is input. -/

noncomputable section
namespace Feit.E7NaturalFullActorCoverR43
open UniversalSemidirectPullback UniversalPullbackMatchedPair

universe u
variable {A U : Type u} [Group A] [Finite A] [Group U] [Finite U]
  {N H : Subgroup A} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  (P : CyclotomicMatchedPairData N H theta (conjugationImage N))
  (hfull : Function.Surjective (conjugationAction N))

include P hfull in
theorem full_actor : conjugationImage N = theta.automorphismStabilizer := by
  apply le_antisymm
  · intro a ha
    exact P.theta_invariant ⟨a, ha⟩
  · have htop : conjugationImage N = ⊤ := MonoidHom.range_eq_top.mpr hfull
    rw [htop]
    exact le_top

variable (C : UniversalPerfectCentralCover U N) (hN : Subgroup.center N = ⊥)
  (chi : OrdinaryIrreducibleCharacter U)
  (hchar : ∀ u, chi.character u = theta.character (C.projection u))

include P hfull hN hchar in
theorem cover_action_image :
    (conjugationImage (normalSubgroup N C)).map
      (MulAut.congr (normalEquiv N C).symm).toMonoidHom = chi.automorphismStabilizer := by
  rw [conjugationImage_transport, full_actor P hfull]
  exact E7CoverFullStabilizerR43.stabilizer_map_lift C hN chi theta hchar

def realization : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer :=
  (ofCover N H C P).realizationOfUpperTrace chi chi.automorphismStabilizer
    (normalEquiv N C).symm (by
      intro n
      obtain ⟨u, rfl⟩ := (normalEquiv N C).surjective n
      rw [(normalEquiv N C).symm_apply_apply]
      calc
        ((ofCover N H C P).upper.character (normalEquiv N C u : Ambient N C) : ℂ) =
            (UniversalPullbackMatchedPair.theta N C (θ := theta)).character (normalEquiv N C u) :=
          (ofCover N H C P).upper_affords _
        _ = theta.character (C.projection u) := theta_character N C u
        _ = chi.character u := (hchar u).symm)
    (cover_action_image P hfull C hN chi hchar)

theorem realization_lower_field :
    (realization P hfull C hN chi hchar).pair.alpha.field = P.alpha.field := by
  change (ofCover N H C P).alpha.field = P.alpha.field
  exact ofCover_alpha_field N H C P

end Feit.E7NaturalFullActorCoverR43
