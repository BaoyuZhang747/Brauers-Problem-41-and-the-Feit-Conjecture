import Feit.E6AllCoversAffordedModelR46
import Feit.E6FullAutomorphismModelTransportR46

/-! Split E6 involution Step2 on literal full Aut(N), for every original
central quotient and all22 original constituents. Uses the SAME already
constructed coefficient-field model; perfect descent derives all-character
invariance and the model is transported to full Aut(N). The selected
fields and precise original Carter/Geck/GM source boundaries are unchanged. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalSplitFullAutR46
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

/-- Compact packaging of the literal full-group model, keeping the large
source representation as one argument during elaboration. -/
def FullAutConclusion {A N : Type} {V : Type*} [Group A] [Group N]
    (K : IntermediateField ℚ ℂ) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (chiN : OrdinaryIrreducibleCharacter N) (R : Representation K A V)
    (lift : A →* MulAut N) : Prop :=
  ∃ hfull : chiN.automorphismStabilizer = ⊤,
    ∃ e : A ≃* chiN.automorphismStabilizer,
    (∀ a, (e a : MulAut N) = lift a) ∧
    ∃ Y : OrdinaryIrreducibleCharacter (MulAut N),
      Y.field ≤ K ∧
      Y.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
        (fullGroupModel chiN hfull (fullActorModel chiN R e))).character ∧
      ∀ n, Y.character (MulAut.conj n) = chiN.character n

private theorem upgrade {A N Q : Type} {V : Type*} [Group A] [Group N] [Group Q]
    [Group.IsPerfect N] (K : IntermediateField ℚ ℂ)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (chiN : OrdinaryIrreducibleCharacter N) (R : Representation K A V)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut Q) (hjsurj : Function.Surjective j)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (hsource : ∃ e : A ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Xi : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Xi.field ≤ K ∧
        Xi.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
          (fullActorModel chiN R e)).character ∧
        ∀ n, Xi.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n) :
    FullAutConclusion K chiN R lift := by
  obtain ⟨e,he,Xi,hfield,hmodel,hinner⟩ := hsource
  have hfull := original_stabilizer_top pi hpi hker chiN j hjsurj lift hlift e he
  obtain ⟨Y,hYfield,hYmodel,hYinner⟩ := model_on_full_automorphism_group chiN hfull
    (fullActorModel chiN R e) Xi hmodel hinner
  exact ⟨hfull,e,he,Y,hYfield.le.trans hfield,hYmodel,hYinner⟩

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
theorem original_split_full_aut (chi : {chi // chi ∈ series})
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
    FullAutConclusion (coefficientField qNat l.1) chiN
      (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
        (n l) (D l) f hgamma heta hge)
      (E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j) := by
  letI : Group.IsPerfect U := C.perfect
  letI : Group.IsPerfect N := Group.IsPerfect.ofSurjective (f := pi) hpi
  let l := actualLabel series constituent hin hdistinct hseries chi
  exact upgrade (coefficientField qNat l.1) chiN
    (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      (n l) (D l) f hgamma heta hge)
    (C.quotientProjection hS pi hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_surjective C pi hS hpi hc)
    (UniversalCentralQuotientAutomorphismsR12.quotientProjection_kernel C pi hS hpi hc)
    j hjsurj (E6CyclicCentreCoverActorR45.lift C pi hpi hc hS j)
    (E6CyclicCentreCoverActorR45.lift_projection C pi hpi hc hS j)
    (original_all_covers_afforded qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
      S s hs rationalSeries hpartition z hz hcentral htwist hmember chi
      C pi hpi hc hS j hj hjsurj hconj chiN hchiN)

end Feit.E6OriginalSplitFullAutR46
