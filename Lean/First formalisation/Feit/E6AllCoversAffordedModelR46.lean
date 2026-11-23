import Feit.E6OriginalFullActorModelR46

/-! Actual selected-field representation on every central quotient's full
character stabilizer, using the canonical lift from the SAME universal
cover. The existing primitive-range K-model is retained literally. The odd-q
cyclic finite multiplier and original natural actor/character identifications
remain precise published structural inputs. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6AllCoversAffordedModelR46
open E6OriginalFullActorModelR46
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
/-- The SAME derived K-model, now on all original central quotients. -/
theorem original_all_covers_afforded (chi : {chi // chi ∈ series})
    (C : UniversalPerfectCentralCover U S) [IsCyclic (Subgroup.center U)]
    (pi : U →* N) (hpi : Function.Surjective pi)
    (hc : pi.ker ≤ Subgroup.center U) (hS : Subgroup.center S = ⊥)
    (j : Ambient gamma eta f hgamma heta hge →* MulAut S)
    (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.val (C.quotientProjection hS pi hpi hc n)) :
    let l := actualLabel series constituent hin hdistinct hseries chi
    ∃ e : Ambient gamma eta f hgamma heta hge ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j a) ∧
      ∃ Xi : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Xi.field ≤ coefficientField qNat l.1 ∧
        Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
          (fullActorModel chiN
            (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
              (n l) (D l) f hgamma heta hge) e)).character ∧
        ∀ n, Xi.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n := by
  letI : Group.IsPerfect U := C.perfect
  letI : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := pi) hpi
  exact original_full_actor_model qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
    I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
    S s hs rationalSeries hpartition z hz hcentral htwist hmember chi
    (C.quotientProjection hS pi hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_surjective C pi hS hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_kernel C pi hS hpi hc)
    j hj hjsurj hconj (E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j)
    (E6CyclicCentreCoverActorR45.lift_projection C pi hpi hc hS j) chiN hchiN

end Feit.E6AllCoversAffordedModelR46
