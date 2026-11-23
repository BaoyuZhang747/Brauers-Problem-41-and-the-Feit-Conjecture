import Feit.E6AllOriginalInvolutionFieldsR44
import Feit.E6InvolutionOriginalRestrictionR44

/-! The SAME constructed selected-field extension restricts to an irreducible
character of the actual S. This consumes the native all-original K-model
construction and the original order-two/order-six restriction equation.
The precise inducing/Hecke dictionary and GM series inputs remain explicit.
No lower comparison or covering-series identification is assumed or claimed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalRestrictedFieldsR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44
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
  (series : Finset (OrdinaryIrreducibleCharacter G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, constituent l ∈ series) (hdistinct : Function.Injective constituent)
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
  (hmember : ∀ chi ∈ series, Irr.ofOrdinary chi ∈ rationalSeries s)

include hchi hmember hs hpartition hz hcentral htwist in
/-- The upper witness is the SAME actual selected-field model, now explicitly
extending the irreducible restriction of the SAME original constituent to S. -/
theorem same_original_restricted_afforded (chi : {chi // chi ∈ series}) :
    let l := originalLabel series constituent hin hdistinct hseries chi
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = chi.val.character ∘ S.subtype ∧
      ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
        (∀ g, Xi.character (SemidirectProduct.inl g) = chi.val.character g) ∧
        (∀ x : S, Xi.character (SemidirectProduct.inl (x : G)) = rho.character x) ∧
        Xi.field ≤ coefficientField qNat l.1 ∧
        Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
          (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal (n l) (D l)
            f hgamma heta hge)).character := by
  let l := originalLabel series constituent hin hdistinct hseries chi
  obtain ⟨Xi, hres, hfield, hmodel⟩ := all_original_afforded
    qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal I J W Tab n D
    f hgamma heta hge series constituent hin hdistinct hseries hchi chi
  obtain ⟨rho, hrho⟩ := E6InvolutionOriginalRestrictionR44.actual_restriction
    S s hs rationalSeries hpartition z hz hcentral htwist (hmember chi.val chi.property)
  refine ⟨rho, hrho, Xi, hres, ?_, hfield, hmodel⟩
  intro x
  exact (hres (x : G)).trans (congrFun hrho x).symm

end Feit.E6OriginalRestrictedFieldsR44
