import Feit.E6OriginalCoverSelectorGenericR48
import Feit.E6OriginalCoverPacketTransportR46
import Feit.E6OriginalSplitFullAutR46

/-! Split E6 clause(iii) on the SAME original covering series as clause(ii).
The literal central-quotient projection and the actual coverMap selector
derive hchiN for each covering character. The selected original K-model
is then transported to full Aut(N). The same selector transports the20/2
subpacket counts. Q and Q(sqrt(q)) are fields of definition here; no
minimal-field or nonrationality assertion is made. Published DL/subset,
Carter/Geck and natural-action inputs remain explicit, with no model,
extension or matched conclusion used as an input. -/
noncomputable section
set_option Elab.async false
set_option pp.sorrySource true
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalSplitCoverModelsR47
open E6OriginalFullActorModelR46 E6AllCoversAffordedModelR46
open E6FullAutomorphismModelTransportR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6ActualInvolutionFieldsR44
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

open E6OriginalCoverPacketTransportR46 E6OriginalCoverSeriesCensusR46
open E6CoverInvolutionCentralScalarR46 E6OriginalSplitFullAutR46
open E6InvolutionPartitionExponentsR43

variable (qNat : ℕ) (hqNat : 1 < qNat) {G : Type} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G)) (thetaOriginal : B →* ℚˣ)
  (I J W Tab : Label → Type*) [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
  (n : ∀ l, I l → Type*) [∀ l i, Fintype (n l i)] [∀ l i, DecidableEq (n l i)]
  [∀ l, AddCommGroup (W l)] [∀ l, Module (coefficientField qNat l.1) (W l)]
  (D : ∀ l : Label, RawSource (coefficientField qNat l.1) l.1 (qNat : coefficientField qNat l.1)
    (J := J l) (W := W l) (Tab := Tab l) B gamma eta gammaB etaB thetaOriginal (n l))
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)
  (series : Finset (Irr G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, Irr.ofOrdinary (constituent l) ∈ series) (hdistinct : Function.Injective (fun l => Irr.ofOrdinary (constituent l)))
  (hseries : series.card = 22)
  (hchi : ∀ l, (constituent l).character =
    (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
      (sourceNormal qNat l.1 B gamma eta gammaB etaB thetaOriginal (n l) (D l))).character)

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
  (j : Ambient gamma eta f hgamma heta hge →* MulAut S)
  (hj : Function.Injective j) (hjsurj : Function.Surjective j)
  (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
    g * SemidirectProduct.inl (x : G) * g⁻¹)

/- A name for the literal factory projection, with its exact equality.
This keeps the factory proof out of the selector's elaboration telescope. -/
variable (pi0 : N →* S) (hpi0Surj : Function.Surjective pi0)
  (hpi0 : pi0 = UniversalPerfectCentralCover.quotientProjection C hS pi hpi hc)

variable (coveringSeries : Set (Irr N))
  (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
  (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
    kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
      chi (z : N) = (kappa z : ℂ) * chi 1)
  (hsource : Set.range
    (coverMap S s hs rationalSeries hpartition z hz hcentral htwist series hmember
      pi0 hpi0Surj) =
      {chi | chi ∈ coveringSeries ∧ CentreTrivial chi})


include hqNat hGB hEB hchi hj hjsurj hconj hpi0 hsource in
/-- Original covering characters, literal20/2 allocation, and the SAME
coefficient-field representation on full Aut(N). -/
theorem original_split_cover_models :
    Nat.card {chi : coveringSeries //
      partitionExponent (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 % 2 = 0} = 20 ∧
    Nat.card {chi : coveringSeries //
      partitionExponent (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 % 2 = 1} = 2 ∧
    (∀ chi : coveringSeries,
      partitionExponent (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 % 2 = 0 →
      coefficientField qNat (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 = ⊥) ∧
    (∀ chi : coveringSeries,
      partitionExponent (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 % 2 = 1 →
      coefficientField qNat (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 =
        E6FullTwistNormalizationR43.quadraticField qNat) ∧
    ∀ chi : coveringSeries,
      let l := actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)
      FullAutConclusion (coefficientField qNat l.1) chi.val.realization
        (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
          (n l) (D l) f hgamma heta hge)
        (E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j) := by
  classical
  have hcount (a : ℤ) := E6OriginalCoverSelectorGenericR48.selectedSource_subpacket_card S s hs rationalSeries
    hpartition z hz hcentral htwist series hmember pi0 hpi0Surj
    coveringSeries hcentre hDL hsource
    (fun c => partitionExponent (actualLabel series constituent hin hdistinct hseries c).1 % 2 = a)
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (hcount 0).trans (by
      simpa only [Nat.card_eq_fintype_card] using
        even_actual_card series constituent hin hdistinct hseries)
  · exact (hcount 1).trans (by
      simpa only [Nat.card_eq_fintype_card] using
        odd_actual_card series constituent hin hdistinct hseries)
  · intro chi heven
    exact field_of_even qNat _ heven
  · intro chi hodd
    exact field_of_odd qNat _ hodd
  · intro chi
    have hchiN (x : N) : chi.val.realization.character x =
        (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi).val (C.quotientProjection hS pi hpi hc x : G) := by
      have hh := E6OriginalCoverSelectorGenericR48.selectedSource_character S s hs rationalSeries
        hpartition z hz hcentral htwist series hmember pi0 hpi0Surj
        coveringSeries hcentre hDL hsource chi x
      exact hh.trans (congrArg (fun y : S => (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi).val (y : G))
        (congrArg (fun p : N →* S => p x) hpi0))
    exact original_split_full_aut qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
      S s hs rationalSeries hpartition z hz hcentral htwist hmember (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)
      C pi hpi hc hS j hj hjsurj hconj chi.val.realization hchiN

end Feit.E6OriginalSplitCoverModelsR47
