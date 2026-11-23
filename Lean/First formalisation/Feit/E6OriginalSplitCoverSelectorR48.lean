import Feit.E6OriginalCoverPacketTransportR46
import Feit.E6ActualInvolutionFieldsR44
import Feit.E6CyclicCentreCoverActorR45

/-! Compact selector for the SAME original split covering series. The
checked selector body is kept opaque to elaboration in large raw-source
statements. Its character equation and subpacket count transport are the
existing coverMap deductions, with the literal quotientProjection. No
new character identification, extension or matched outcome is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
namespace Feit.E6OriginalSplitCoverSelectorR48
open E6OriginalCoverPacketTransportR46 E6OriginalCoverSeriesCensusR46
open E6CoverInvolutionCentralScalarR46 E6OriginalSeriesExhaustionR44
open E6ActualInvolutionFieldsR44
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local irreducible] UniversalPerfectCentralCover.quotientProjection
  E6OriginalCoverSeriesCensusR46.coverMap E6OriginalCoverSeriesCensusR46.sourceRestriction

variable {G : Type} [Group G] [Finite G]
  (series : Finset (Irr G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, Irr.ofOrdinary (constituent l) ∈ series)
  (hdistinct : Function.Injective (fun l => Irr.ofOrdinary (constituent l)))
  (hseries : series.card = 22)

variable {H : Type} [Group H] (S : Subgroup G) [S.Normal]
  [IsMulCommutative (G ⧸ S)] (s : H) (hs : orderOf s = 2)
  (rationalSeries : H → Set (Irr G))
  (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (rationalSeries t) (rationalSeries u))
  (z : (G ⧸ S →* ℂˣ) → H)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center H)
  (htwist : ∀ ell, ell ≠ 1 → ∀ chi ∈ rationalSeries s,
    chi.twist (ell.comp (QuotientGroup.mk' S)) ∈ rationalSeries (s * z ell))
  (hmember : ∀ chi ∈ series, chi ∈ rationalSeries s)

variable {U N : Type} [Group U] [Group N] [Finite N]


variable (C : UniversalPerfectCentralCover U S) [IsCyclic (Subgroup.center U)]
  (pi : U →* N) (hpi : Function.Surjective pi)
  (hc : pi.ker ≤ Subgroup.center U) (hS : Subgroup.center S = ⊥)
local notation "coverProjection" => UniversalPerfectCentralCover.quotientProjection C hS pi hpi hc
local notation "coverSurjective" =>
  UniversalCentralQuotientAutomorphismsR12.quotientProjection_surjective C pi hS hpi hc

variable (coveringSeries : Set (Irr N))
  (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
  (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
    kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
      chi (z : N) = (kappa z : ℂ) * chi 1)
  (hsource : Set.range
    (coverMap S s hs rationalSeries hpartition z hz hcentral htwist series hmember
      (coverProjection) (coverSurjective)) =
      {chi | chi ∈ coveringSeries ∧ CentreTrivial chi})

@[irreducible] def selectedSource (cov : coveringSeries) : {c : Irr G // c ∈ series} :=
  @sourceOf G H ‹Group G› ‹Finite G› ‹Group H› S ‹S.Normal›
    ‹IsMulCommutative (G ⧸ S)› s hs rationalSeries hpartition z hz hcentral htwist series hmember
    N ‹Group N› ‹Finite N›
    (coverProjection) (coverSurjective) coveringSeries hcentre hDL hsource cov

theorem selectedSource_eq (cov : coveringSeries) :
    selectedSource series S s hs rationalSeries hpartition z hz hcentral htwist hmember C pi hpi hc hS coveringSeries hcentre hDL hsource cov =
      @sourceOf G H ‹Group G› ‹Finite G› ‹Group H› S ‹S.Normal›
    ‹IsMulCommutative (G ⧸ S)› s hs rationalSeries hpartition z hz hcentral htwist series hmember
    N ‹Group N› ‹Finite N›
        (coverProjection) (coverSurjective) coveringSeries hcentre hDL hsource cov := by
  unfold selectedSource
  rfl

theorem selectedSource_character (cov : coveringSeries) (n : N) :
    cov.val.realization.character n =
      (selectedSource series S s hs rationalSeries hpartition z hz hcentral htwist hmember C pi hpi hc hS coveringSeries hcentre hDL hsource cov).val ((coverProjection) n : G) := by
  rw [selectedSource_eq]
  exact @sourceOf_character G H ‹Group G› ‹Finite G› ‹Group H› S ‹S.Normal›
    ‹IsMulCommutative (G ⧸ S)› s hs rationalSeries hpartition z hz hcentral htwist
    series hmember N ‹Group N› ‹Finite N› (coverProjection) (coverSurjective) coveringSeries hcentre hDL hsource cov n

theorem selectedSource_subpacket_card (p : {c : Irr G // c ∈ series} → Prop) :
    Nat.card {cov : coveringSeries // p (selectedSource series S s hs rationalSeries hpartition z hz hcentral htwist hmember C pi hpi hc hS coveringSeries hcentre hDL hsource cov)} =
      Nat.card {c : {c : Irr G // c ∈ series} // p c} := by
  simp only [selectedSource_eq]
  exact @sourceOf_subpacket_card G H ‹Group G› ‹Finite G› ‹Group H› S ‹S.Normal›
    ‹IsMulCommutative (G ⧸ S)› s hs rationalSeries hpartition z hz hcentral htwist
    series hmember N ‹Group N› ‹Finite N› (coverProjection) (coverSurjective) coveringSeries hcentre hDL hsource p

end Feit.E6OriginalSplitCoverSelectorR48
