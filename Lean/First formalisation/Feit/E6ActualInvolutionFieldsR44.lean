import Feit.E6AllOriginalInvolutionFieldsR44
import Feit.E6InvolutionOriginalRestrictionR44
import Feit.E6OriginalIrrSeriesExhaustionR44

/-! Split E6 Step2 on the ORIGINAL trace characters. The same actual
Hecke constituents are distinct after Irr.ofOrdinary, not merely as matrix
records. The native actual-label exhaustion, original K-model construction,
and S-restriction equation are composed without any extension/field output
premise. Lower matching and covering-series identification remain separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6ActualInvolutionFieldsR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

private theorem attach_restriction {A G : Type} [Group A] [Group G]
    (j : G →* A) (S : Subgroup G) (K : IntermediateField ℚ ℂ)
    (u v : G → ℂ) (model : A → ℂ) (huv : u = v)
    (hupper : ∃ Xi : OrdinaryIrreducibleCharacter A,
      (∀ g, Xi.character (j g) = u g) ∧ Xi.field ≤ K ∧ Xi.character = model)
    (hlower : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = v ∘ S.subtype) :
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = v ∘ S.subtype ∧
      ∃ Xi : OrdinaryIrreducibleCharacter A,
        (∀ g, Xi.character (j g) = v g) ∧
        (∀ x : S, Xi.character (j (x : G)) = rho.character x) ∧
        Xi.field ≤ K ∧ Xi.character = model := by
  obtain ⟨Xi,hres,hfield,hmodel⟩ := hupper
  obtain ⟨rho,hrho⟩ := hlower
  have hXi (g : G) : Xi.character (j g) = v g :=
    (hres g).trans (congrFun huv g)
  exact ⟨rho,hrho,Xi,hXi,fun x => (hXi x).trans (congrFun hrho x).symm,hfield,hmodel⟩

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

include hchi hmember hs hpartition hz hcentral htwist in
/-- The SAME constructed extension affords each ORIGINAL character and its
irreducible restriction to S, over the selected literal coefficient field. -/
theorem actual_restricted_afforded (chi : {chi // chi ∈ series}) :
    let l := actualLabel series constituent hin hdistinct hseries chi
    ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = (chi.val : G → ℂ) ∘ S.subtype ∧
      ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
        (∀ g, Xi.character (SemidirectProduct.inl g) = chi.val g) ∧
        (∀ x : S, Xi.character (SemidirectProduct.inl (x : G)) = rho.character x) ∧
        Xi.field ≤ coefficientField qNat l.1 ∧
        Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
          (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal (n l) (D l)
            f hgamma heta hge)).character := by
  let l := actualLabel series constituent hin hdistinct hseries chi
  exact attach_restriction SemidirectProduct.inl S (coefficientField qNat l.1)
    (constituent l).character (chi.val : G → ℂ) _
    (selected_model_character series constituent hin hdistinct hseries chi)
    (source_affords qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      (n l) (D l) f hgamma heta hge (constituent l) (hchi l))
    (E6InvolutionOriginalRestrictionR44.actual_restriction S s hs rationalSeries
      hpartition z hz hcentral htwist (hmember chi.val chi.property))

include hmember hs hpartition hz hcentral htwist in
/-- Distinctness is of actual trace restrictions, not representation records. -/
theorem actual_restrictions_injective :
    Function.Injective (fun chi : {chi // chi ∈ series} =>
      (chi.val : G → ℂ) ∘ S.subtype) := by
  intro chi psi he
  apply Subtype.ext
  exact E6InvolutionOriginalRestrictionR44.restriction_injective
    S s hs rationalSeries hpartition z hz hcentral htwist
    (hmember chi.val chi.property) (hmember psi.val psi.property) he

include hchi hmember hs hpartition hz hcentral htwist in
/-- Exactly20 even and2 odd ORIGINAL trace characters, all with distinct
irreducible S restrictions and their derived actual selected-field models.
These are field upper bounds, not minimal fields or two nonrational traces. -/
theorem actual_split_step2 :
    Fintype.card {chi : {chi // chi ∈ series} //
      E6InvolutionPartitionExponentsR43.partitionExponent
        (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0} = 20 ∧
    Fintype.card {chi : {chi // chi ∈ series} //
      E6InvolutionPartitionExponentsR43.partitionExponent
        (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 1} = 2 ∧
    Function.Injective (fun chi : {chi // chi ∈ series} =>
      (chi.val : G → ℂ) ∘ S.subtype) ∧
    (∀ chi : {chi // chi ∈ series},
      E6InvolutionPartitionExponentsR43.partitionExponent
        (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0 →
      coefficientField qNat (actualLabel series constituent hin hdistinct hseries chi).1 = ⊥) ∧
    (∀ chi : {chi // chi ∈ series},
      E6InvolutionPartitionExponentsR43.partitionExponent
        (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 1 →
      coefficientField qNat (actualLabel series constituent hin hdistinct hseries chi).1 =
        E6FullTwistNormalizationR43.quadraticField qNat) ∧
    ∀ chi : {chi // chi ∈ series},
      let l := actualLabel series constituent hin hdistinct hseries chi
      ∃ rho : OrdinaryIrreducibleCharacter S,
        rho.character = (chi.val : G → ℂ) ∘ S.subtype ∧
        ∃ Xi : OrdinaryIrreducibleCharacter (Ambient gamma eta f hgamma heta hge),
          (∀ g, Xi.character (SemidirectProduct.inl g) = chi.val g) ∧
          (∀ x : S, Xi.character (SemidirectProduct.inl (x : G)) = rho.character x) ∧
          Xi.field ≤ coefficientField qNat l.1 ∧
          Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
            (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal (n l) (D l)
              f hgamma heta hge)).character := by
  refine ⟨even_actual_card series constituent hin hdistinct hseries,
    odd_actual_card series constituent hin hdistinct hseries, ?_,
    (fun chi h => field_of_even qNat _ h), (fun chi h => field_of_odd qNat _ h), ?_⟩
  · exact actual_restrictions_injective series S s hs rationalSeries hpartition z hz hcentral htwist hmember
  · exact actual_restricted_afforded qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
      S s hs rationalSeries hpartition z hz hcentral htwist hmember

end Feit.E6ActualInvolutionFieldsR44
