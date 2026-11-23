import Feit.E8RankOneOriginalMatchedR48
import Feit.E8RankOneOriginalFieldsR48

/-! Exhaust the original E8 E7*A1 involution series with the SAME compatible
Jordan/HC pairs. In the original application I indexes unipotent characters
of the prescribed E7 Levi, theta is their actual epsilon-twist inflated to
the prescribed parabolic, and series is the original involution series.
Only this cited original incidence/decomposition is supplied. The pair and
its lower field, as well as the upper-field containment, are constructed.
The original full natural action/normal-group transport is a separate native
caller. No cardinality-only relabelling or matched-pair input is used here.
-/
noncomputable section
set_option Elab.async false
namespace Feit.E8RankOneOriginalSeriesR48
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CoprimeMultiplicitySourceGeometryR2

theorem original_series_matched
    {A I : Type} [Group A] [Finite A] (N H : Subgroup A)
    [N.Normal] [IsCyclic (A ⧸ N)]
    (hcover : N ⊔ H = ⊤) (hproper : N ⊓ H < N)
    (hcentral : Subgroup.centralizer (N : Set A) = ⊥)
    (theta : I → Irr (N.subgroupOf H)) (chi0 chi1 : I → Irr N)
    (htheta : ∀ i (a : H) (m : N.subgroupOf H),
      theta i (conjugationAction (N.subgroupOf H) a m) = theta i m)
    (q : ℕ) (hq : 1 < q) (hGM : ∀ i, (chi1 i).degree = q * (chi0 i).degree)
    (hdecomp : ∀ i, inducedCharacterFunction (H.subgroupOf N)
      (intersectionCharacter N H (theta i)) = fun n => chi0 i n + chi1 i n)
    (series : Set (Irr N))
    (hsource : ∀ chi ∈ series, ∃ i b, chi = branch (chi0 i) (chi1 i) b)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N)
    (hH : BrauerRealisationInput H) (chi : Irr N) (hchi : chi ∈ series) :
    ∃ i, ∃ P : CyclotomicMatchedPairData N H chi.realization (conjugationImage N),
      P.alpha = (theta i).realization.pullbackOfEquiv (intersectionEquiv N H).symm ∧
      P.alpha.field = (theta i).field ∧ chi.field ≤ (theta i).field := by
  obtain ⟨i, b, rfl⟩ := hsource chi hchi
  obtain ⟨Y, Xs, hY, hXs, hmatched⟩ :=
    E8RankOneOriginalMatchedR48.original_rank_one_matched
      N H hcover hproper hcentral (theta i) (htheta i) (chi0 i) (chi1 i)
      q hq (hGM i) (hdecomp i) hA hN hH
  obtain ⟨P, hp, hf, _, _⟩ := hmatched b
  have hfields := E8RankOneOriginalFieldsR48.original_pair_field_le
    N H (theta i) (chi0 i) (chi1 i) q hq (hGM i) (hdecomp i) hN
  refine ⟨i, P, hp, hf, ?_⟩
  cases b
  · exact hfields.1
  · exact hfields.2

#check original_series_matched
end Feit.E8RankOneOriginalSeriesR48
