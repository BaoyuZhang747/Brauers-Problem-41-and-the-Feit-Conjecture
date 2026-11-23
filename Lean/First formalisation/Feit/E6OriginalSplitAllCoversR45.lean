import Feit.E6OriginalFullSplitMatchedR45
import Feit.E6SplitOriginalPeriodsR45
import Feit.E6CyclicCentreCoverActorR45

/-! Literal final split application on every central quotient of the given
universal cover. The original raw Hecke/GM models and cyclic/diagonal geometry
remain precise inputs. Canonical product-actor clauses and the natural lift
on the specified quotient are now derived by the retained native factories.
No upper extension, actor equivalence, lower line or matched conclusion is input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalSplitAllCoversR45
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6InvolutionGaussFieldR44 E6LiteralNormalRestrictionR44 CyclicNormCarrier
open E6ActualQuadraticMatchedR44 E6OriginalBorelAmbientR44
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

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

include hqNat hGB hEB hchi hmember hs hpartition hz hcentral htwist in
/-- Both split branches, using the actual quotient lift and canonical actors. -/
theorem original_split_all_covers (chi : {chi // chi ∈ series})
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
    (C : UniversalPerfectCentralCover U S) [IsCyclic (Subgroup.center U)]
    (pi : U →* N) (hpi : Function.Surjective pi)
    (hc : pi.ker ≤ Subgroup.center U) (hS : Subgroup.center S = ⊥)
    (j : Ambient gamma eta f hgamma heta hge →* MulAut S)
    (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.val (C.quotientProjection hS pi hpi hc n))
    (hA : BrauerRealisationInput (Ambient gamma eta f hgamma heta hge))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hSub : ∀ V : Subgroup (Ambient gamma eta f hgamma heta hge), BrauerRealisationInput V)
    (hCSub : ∀ V : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput V) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field =
        (if E6InvolutionPartitionExponentsR43.partitionExponent
          (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0
          then ⊥ else lowerField p) ∧ P.pair.alpha.degree = 1 := by
  letI : Group.IsPerfect U := C.perfect
  letI : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := pi) hpi
  let a := productHom 2 f gamma eta hgamma heta hge
  let L := E6SplitOriginalPeriodsR45.originalLowerSource f a (embedded a S) Delta a0 p
    hp ha0 hSD haS hcomm hdisjoint hgL hgD hfL hfD hnoncomm
  exact E6OriginalFullSplitMatchedR45.original_split_full_matched
    qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal I J W Tab n D f
    hgamma heta hge series constituent hin hdistinct hseries hchi S s hs rationalSeries
    hpartition z hz hcentral htwist hmember chi p hqp hcover hproper
    (E6SplitOriginalPeriodsR45.middle f a) L heval
    (C.quotientProjection hS pi hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_surjective C pi hS hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_kernel C pi hS hpi hc)
    j hj hjsurj hconj (E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j)
    (E6CyclicCentreCoverActorR45.lift_projection C pi hpi hc hS j)
    chiN hchiN hA hCC hSub hCSub

end Feit.E6OriginalSplitAllCoversR45
