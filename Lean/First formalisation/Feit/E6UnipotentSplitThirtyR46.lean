import Feit.E6UnipotentSplitHCOriginalR46

/-! All thirty original split E6 unipotent characters on ONE prescribed
covering group. RawCase is indexed by that group and exact ordinary character;
its only constructors contain the raw toral/non-toral HC source and original
actor dictionary. Initial arbitrary Malle and K-valued graph extensions are
precise background inputs, while normalized X, its return and the matched
pair are constructed. The GM Table 4.12 occurrence/distinctness/exhaustion
source identifies Fin25 + (Fin3 + Fin2) with the original unipotent series.
This source packaging has zero independent mathematical proof-work credit. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6UnipotentSplitThirtyR46
open Representation NumberField IsDedekindDomain
open E6UnipotentSplitOriginalActorR46 E6UnipotentSplitHCOriginalR46
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

inductive RawCase (K : IntermediateField ℚ ℂ) :
    (N : Type) → [Group N] → OrdinaryIrreducibleCharacter N → Prop where
  | toral
      {G I X Y : Type} [groupG : Group G] [fintypeG : Fintype G] [fintypeI : Fintype I]
        [addX : AddCommGroup X] [moduleX : Module ℚ X] [addY : AddCommGroup Y] [moduleY : Module ℚ Y]
        {P : RootPairing I ℚ X Y} [crystallographic : P.IsCrystallographic] [reduced : P.IsReduced]
        {b : P.Base} {B : BNSubgroups G} (C : RootCoordinates P b B)
        {p : ℕ} (hstruct : StructuralDomain C p)
        (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
        (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
          C hstruct hroot hlevi)
        (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
        (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
        (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
        {k : Type} [fieldk : Field k] [fintypek : Fintype k] {pin : SplitFieldPinning C k}
        (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
        (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
        (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
        (hAmbient : BrauerRealisationInput (Ambient F.phi))
        (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
        (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
      (chi : Irr G)
        (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
          (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
            J hJ rho)).character (chi : G → ℂ) ≠ 0)
        (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
        (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
        (alpha : ℂ)
        (UG : Set (Irr G)) (omegaG : UG → ℂ)
      [dimK : FiniteDimensional ℚ K] (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
        (alphaUnit : cyclotomicClosureˣ) (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alpha)
        (hinv : ∀ g, chi (F.phi g) = chi g)
        (models : Models F.phi K hK hI alphaUnit)
      {Gamma : Type} [groupGamma : Group Gamma] [finiteGamma : Finite Gamma]
        (action : Subgroup.zpowers F.phi × Gamma →* MulAut G)
      (O : OriginalData F.phi action chi f K alphaUnit)
          (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
          (hrootOne : alpha ^ f = 1)
          (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
            (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
            UG omegaG 1)
      : RawCase K O.N O.chiN
  | nontoral
      {G I X Y : Type} [groupG : Group G] [fintypeG : Fintype G] [fintypeI : Fintype I]
        [addX : AddCommGroup X] [moduleX : Module ℚ X] [addY : AddCommGroup Y] [moduleY : Module ℚ Y]
        {P : RootPairing I ℚ X Y} [crystallographic : P.IsCrystallographic] [reduced : P.IsReduced]
        {b : P.Base} {B : BNSubgroups G} (C : RootCoordinates P b B)
        {p : ℕ} (hstruct : StructuralDomain C p)
        (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
        (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
          C hstruct hroot hlevi)
        (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
        (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
        (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
        {k : Type} [fieldk : Field k] [fintypek : Fintype k] {pin : SplitFieldPinning C k}
        (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
        (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
        (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
        (hAmbient : BrauerRealisationInput (Ambient F.phi))
        (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
        (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
        (hNL : BrauerRealisationInput
          (Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
        (hQL : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
          BrauerRealisationInput (carrier F.phi (C.levi J) 1 ⧸
            Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
      (chi : Irr G)
        (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
          (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
            J hJ rho)).character (chi : G → ℂ) ≠ 0)
        (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
        {H : Type} [groupH : Group H] [finiteH : Finite H] (pi : C.levi J →* H) (psi : MulAut H)
        (thetaH : Irr H)
        (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
          pi psi (sourceCharacter C J rho hirr) thetaH)
        (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
        (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
        (q0 : Kˣ) (hq : (q0 : K) = (p : K) ^ f)
        (a : ℤ)
        (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
        (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * ((q0 : K) : ℂ) ^ a)
        (halpha : alpha ^ f = xi)
        (UG : Set (Irr G)) (omegaG : UG → ℂ)
        (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
          C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp UG omegaG xi)
      [dimK : FiniteDimensional ℚ K] (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
        (alphaUnit : cyclotomicClosureˣ) (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alpha)
        (hinv : ∀ g, chi (F.phi g) = chi g)
        (models : Models F.phi K hK hI alphaUnit)
      {Gamma : Type} [groupGamma : Group Gamma] [finiteGamma : Finite Gamma]
        (action : Subgroup.zpowers F.phi × Gamma →* MulAut G)
      (O : OriginalData F.phi action chi f K alphaUnit)
          (D : ∀ v : Places F.phi K hK hI alphaUnit,
            ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
            CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (baseField F.phi K hK hI alphaUnit)) H psi f
              (Units.map ((localBaseEmbedding F.phi K hK hI alphaUnit) v).toMonoidHom ((Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda))) (Units.map ((localBaseEmbedding F.phi K hK hI alphaUnit) v).toMonoidHom q0)
              (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
                pi psi ((sourceCharacter C J rho hirr)) thetaH hquot K hlambdaK ((localBaseEmbedding F.phi K hK hI alphaUnit) v)))
          (hcompare : ∀ (v : Places F.phi K hK hI alphaUnit),
            ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
            ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
            (∀ x : (coefficientField F.phi K hK hI alphaUnit), j (IntermediateField.inclusion
              (finiteAmbient F.phi K hK hI alphaUnit).toAmbient.field_le_closure x) =
                (models v).coefficientEmbedding x) →
            CyclotomicVirtualTraceComparisonInputR29.Input ((carrier F.phi (C.levi J) 1)) (models v).closure j)
      : RawCase K O.N O.chiN

theorem RawCase.matched {K : IntermediateField ℚ ℂ} {N : Type} [Group N]
    {chiN : OrdinaryIrreducibleCharacter N} (h : RawCase K N chiN) :
    ∃ T : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  cases h with
  | @toral G I X Y groupG fintypeG fintypeI addX moduleX addY moduleY P crystallographic reduced b B C p hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 k fieldk fintypek pin F J hJ d rho hirr hcusp hAmbient hHP hHL chi hocc hlambdaK hchiK f hf horder alpha UG omegaG dimK hK hI alphaUnit halphaUnit hinv models Gamma groupGamma finiteGamma action O hlambda hrootOne hFrobOne =>
    exact original_toral_matched
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
      (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
      (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
      (f := f) (hf := hf) (horder := horder) (alpha := alpha)
      (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
      (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models)
      (action := action)
      O hlambda hrootOne hFrobOne
  | @nontoral G I X Y groupG fintypeG fintypeI addX moduleX addY moduleY P crystallographic reduced b B C p hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 k fieldk fintypek pin F J hJ d rho hirr hcusp hAmbient hHP hHL hNL hQL chi hocc hlambdaK hchiK H groupH finiteH pi psi thetaH hquot f hf horder bLambda q0 hq a xi alpha m hm hxi hfull halpha UG omegaG hFrob dimK hK hI alphaUnit halphaUnit hinv models Gamma groupGamma finiteGamma action O D hcompare =>
    exact original_nontoral_matched
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
      (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
      (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
      (f := f) (hf := hf) (horder := horder) (alpha := alpha)
      (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
      (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models)
      (action := action)
      (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
      (bLambda := bLambda) (q0 := q0) (hq := hq) (a := a) (xi := xi)
      (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
      O D hcompare

abbrev Label := Fin 25 ⊕ (Fin 3 ⊕ Fin 2)

theorem label_card : Nat.card Label = 30 := by
  simp only [Label,Nat.card_sum,Nat.card_fin]

/-- Same original covering group and character in every one of the thirty cases. -/
theorem original_split_thirty {N : Type} [Group N]
    (K : IntermediateField ℚ ℂ) (series : Set (Irr N))
    (chi : Label → Irr N) (hMember : ∀ l, chi l ∈ series)
    (hDistinct : Function.Injective chi)
    (hExhaust : ∀ x ∈ series, ∃ l, chi l = x)
    (source : ∀ l, RawCase K N (chi l).realization) :
    Nat.card series = 30 ∧ ∀ x ∈ series,
      ∃ T : CyclotomicMatchedPairRealization N x.realization x.realization.automorphismStabilizer,
        T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  let e : Label ≃ series := Equiv.ofBijective (fun l => ⟨chi l,hMember l⟩) (by
    constructor
    · intro l m he
      exact hDistinct (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      obtain ⟨l,hl⟩ := hExhaust x hx
      exact ⟨l,Subtype.ext hl⟩)
  refine ⟨(Nat.card_congr e.symm).trans label_card,?_⟩
  intro x hx
  obtain ⟨l,rfl⟩ := hExhaust x hx
  exact (source l).matched

end Feit.E6UnipotentSplitThirtyR46
