import Feit.E6ActualInvolutionFieldsR44
import Feit.E6RationalBorelMatchedR44

/-! Actual rational twenty-character branch of split e6:involution.
The upper extension and its rational field bound are derived from the SAME
Hecke primitive range and actual trace-character selector. Its original S
restriction and the actual covering character are retained. The original
Borel base factorisation (derived from the central-isogeny/Lang proof), its
proper intersection, and the natural full actor identification remain explicit
geometric inputs. No upper extension, upper field, lower character or matched
pair is supplied as a hypothesis. The cardinal twenty is already the native
actual even-label census; this theorem applies to each such original character.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6RationalOriginalTwentyR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6LiteralNormalRestrictionR44 E6OriginalBorelAmbientR44
open CentralInflationGeometryR11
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

include hqNat hGB hEB hchi hmember hs hpartition hz hcentral htwist in
theorem original_rational_matched (chi : {chi // chi ∈ series})
    (heven : E6InvolutionPartitionExponentsR43.partitionExponent
      (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g)
    (hproper : S ⊓ B < S)
    {N : Type} [Group N] [Finite N] (pi : N →* S)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : Ambient gamma eta f hgamma heta hge ≃* C)
    (hOriginalS : (embedded (productHom 2 f gamma eta hgamma heta hge) S).map
      e.toMonoidHom = innerSubgroup C hC)
    (hInner : ∀ n : N, e.symm (innerMap C hC n) =
      SemidirectProduct.inl ((pi n : S) : G))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hInflation : ∀ n : N, chiN.character n = chi.val ((pi n : S) : G))
    (hA : BrauerRealisationInput (Ambient gamma eta f hgamma heta hge))
    (hCC : BrauerRealisationInput C)
    (hSub : ∀ U : Subgroup (Ambient gamma eta f hgamma heta hge), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup C, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN C,
      P.pair.alpha.field = ⊥ ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨rho, hrho, Xi, hXi, hXiS, hfield, hmodel⟩ :=
    E6ActualInvolutionFieldsR44.actual_restricted_afforded qNat hqNat B gamma eta
      gammaB etaB hGB hEB thetaOriginal I J W Tab n D f hgamma heta hge
      series constituent hin hdistinct hseries hchi S s hs rationalSeries
      hpartition z hz hcentral htwist hmember chi
  let a := productHom 2 f gamma eta hgamma heta hge
  letI : (embedded a S).Normal := by
    apply Subgroup.Normal.of_map_injective (φ := e.toMonoidHom) e.injective
    rw [hOriginalS]
    infer_instance
  have hgB : ∀ b ∈ B, gamma b ∈ B := by
    intro b hb
    rw [hGB (⟨b, hb⟩ : B)]
    exact (gammaB (⟨b, hb⟩ : B)).property
  have heB : ∀ b ∈ B, eta b ∈ B := by
    intro b hb
    rw [hEB (⟨b, hb⟩ : B)]
    exact (etaB (⟨b, hb⟩ : B)).property
  have hQ : Xi.field ≤ ⊥ := by
    simpa only [field_of_even qNat _ heven] using hfield
  exact E6RationalBorelMatchedR44.same_upper_matched a S B
    (original_actor_stability B gamma eta f hgamma heta hge hgB heB)
    hcover hproper (Irr.ofOrdinary Xi) rho hXiS
    (by simpa only [Irr.field_ofOrdinary] using hQ) C hC e hOriginalS chiN
    (fun x => by
      change Xi.character (e.symm (innerMap C hC x)) = chiN.character x
      rw [hInner, hXi, hInflation])
    hA hCC hSub hCSub

end Feit.E6RationalOriginalTwentyR44
