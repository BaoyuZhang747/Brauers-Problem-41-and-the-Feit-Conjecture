import Feit.E6OriginalCoverSelectorGenericR48
import Feit.E6OriginalCoverPacketTransportR46
import Feit.E6OriginalSplitAllCoversR45

/-! Split E6 clause(i) on the SAME original covering series as clause(ii).
The literal central-quotient coverMap selector derives the covering
character equation rather than assuming a second character dictionary.
The retained original split all-covers theorem then constructs the matched
pair with its exact lower field and degree. Original geometry, Gauss sum,
Brauer realization and published Hecke/DL inputs remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalSplitCoverMatchedR48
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
open E6CoverInvolutionCentralScalarR46 E6OriginalSplitAllCoversR45
open E6InvolutionPartitionExponentsR43 E6InvolutionGaussFieldR44
open E6LiteralNormalRestrictionR44 CyclicNormCarrier E6ActualQuadraticMatchedR44
open E6OriginalBorelAmbientR44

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
/-- Original covering-character matched pair, with no independent hchiN input. -/
theorem original_split_cover_matched (chi : coveringSeries)
    (p : ℕ) [NeZero p] (hqp : qNat = p ^ f)
    [(embedded (productHom 2 f gamma eta hgamma heta hge) S).Normal]
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g) (hproper : S ⊓ B < S)
    (Delta : Subgroup (Ambient gamma eta f hgamma heta hge)) [IsMulCommutative Delta]
    (a0 : Ambient gamma eta f hgamma heta hge) (hp : 0 < lowerPeriod p)
    (ha0 : orderOf a0 = lowerPeriod p)
    (hSD : embedded (productHom 2 f gamma eta hgamma heta hge) S ⊔ Delta =
      (SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range)
    (haS : a0 ∈ embedded (productHom 2 f gamma eta hgamma heta hge) S)
    (hcomm : ∀ l : Subgroup.zpowers a0, ∀ d : Delta,
      Commute (l : Ambient gamma eta f hgamma heta hge) d)
    (hdisjoint : Subgroup.zpowers a0 ⊓ Delta = ⊥)
    (hgL : SemidirectProduct.inr (Multiplicative.ofAdd 1, 1) ∈
      Subgroup.centralizer (Subgroup.zpowers a0 : Set (Ambient gamma eta f hgamma heta hge)))
    (hgD : SemidirectProduct.inr (Multiplicative.ofAdd 1, 1) ∈
      Subgroup.normalizer (Delta : Set (Ambient gamma eta f hgamma heta hge)))
    (hfL : SemidirectProduct.inr (1, Multiplicative.ofAdd 1) ∈
      Subgroup.centralizer (Subgroup.zpowers a0 : Set (Ambient gamma eta f hgamma heta hge)))
    (hfD : SemidirectProduct.inr (1, Multiplicative.ofAdd 1) ∈
      Subgroup.normalizer (Delta : Set (Ambient gamma eta f hgamma heta hge)))
    (hnoncomm : ¬ IsMulCommutative
      (embedded (productHom 2 f gamma eta hgamma heta hge) S))
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun k => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (k ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (hA : BrauerRealisationInput (Ambient gamma eta f hgamma heta hge))
    (hCC : BrauerRealisationInput chi.val.realization.automorphismStabilizer)
    (hSub : ∀ V : Subgroup (Ambient gamma eta f hgamma heta hge), BrauerRealisationInput V)
    (hCSub : ∀ V : Subgroup chi.val.realization.automorphismStabilizer, BrauerRealisationInput V) :
    ∃ P : CyclotomicMatchedPairRealization N chi.val.realization chi.val.realization.automorphismStabilizer,
      P.pair.alpha.field =
        (if E6InvolutionPartitionExponentsR43.partitionExponent
          (actualLabel series constituent hin hdistinct hseries (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)).1 % 2 = 0
          then ⊥ else lowerField p) ∧ P.pair.alpha.degree = 1 := by
  have hchiN (x : N) : chi.val.realization.character x =
      (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi).val (C.quotientProjection hS pi hpi hc x : G) := by
    have hh := E6OriginalCoverSelectorGenericR48.selectedSource_character S s hs rationalSeries
      hpartition z hz hcentral htwist series hmember pi0 hpi0Surj
      coveringSeries hcentre hDL hsource chi x
    exact hh.trans (congrArg (fun y : S => (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi).val (y : G))
      (congrArg (fun p : N →* S => p x) hpi0))
  exact original_split_all_covers qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
    I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
    S s hs rationalSeries hpartition z hz hcentral htwist hmember (E6OriginalCoverSelectorGenericR48.selectedSource S s hs rationalSeries hpartition z hz hcentral htwist series hmember pi0 hpi0Surj coveringSeries hcentre hDL hsource chi)
    p hqp hcover hproper Delta a0 hp ha0 hSD haS hcomm hdisjoint hgL hgD hfL hfD hnoncomm heval
    C pi hpi hc hS j hj hjsurj hconj chi.val.realization hchiN hA hCC hSub hCSub

end Feit.E6OriginalSplitCoverMatchedR48
