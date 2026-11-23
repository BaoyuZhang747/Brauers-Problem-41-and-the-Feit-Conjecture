import Feit.E7OddOriginalCarrierMatchedR54
import Feit.E8UnipotentPhaseGlobalR37
import Feit.OrdinaryFieldCarterGlobalR33

/-! Original odd E7 raw-upper-to-lower composition. The principal and
nonprincipal branches each construct one Z from the exact retained HC raw
inputs before the same alpha is used to construct Y and the literal pair.
No upper extension, return, lower line or matched/source result is assumed.
Actual E7 population of the geometric/source dictionaries and full-actor
recognition remain internal, and no all76 census is asserted here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OddRawUpperMatchedR54
open Representation NumberField IsDedekindDomain
open OrdinaryFieldLocalGlobalUpperR32 OrdinaryFieldOriginalBaseExplicitR33
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal)
open CyclicLiftRestrictionR15 (lowerEquiv)
open LocalCyclotomicRestrictionR29 (localRestriction)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups G} (C : RootCoordinates P b B)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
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

local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "NormalInd" => Representation.ind (Subgroup.subtype (C.parabolic b J))
  (standardInflated C (geo) J hJ rho)
local notation "HL" => carrier F.phi (C.levi J) 1
local notation "lambda" => sourceCharacter C J rho hirr
local notation "proj" => (SemidirectProduct.rightHom : Ambient F.phi →* Subgroup.zpowers F.phi)

variable (chi : Irr G)
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : G → ℂ) ≠ 0)
  (K : IntermediateField ℚ ℂ) (hlambdaK : (sourceCharacter C J rho hirr).field ≤ K) (hchiK : chi.field ≤ K)
  {H : Type*} [Group H] [Finite H] (pi : C.levi J →* H) (psi : MulAut H)
  (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : Kˣ) (hq : (q0 : K) = (p : K) ^ f)
  (r : K) (hr : r ≠ 0) (a : ℤ)
  (hrOriginal : (r : ℂ) = ((p : ℝ) ^ ((a : ℝ) / 2) : ℝ))
  (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * (r : ℂ) ^ f)
  (halpha : alpha ^ f = xi)
  (UG : Set (Irr G)) (omegaG : UG → ℂ)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda

variable [FiniteDimensional ℚ K] (hK : K ≤ cyclotomicClosure) (hI : Complex.I ∈ K)
  (alphaUnit : cyclotomicClosureˣ) (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alpha)
  (hinv : ∀ g, chi (F.phi g) = chi g)
  (models : Models F.phi K hK hI alphaUnit)

local notation "E" => coefficientField F.phi K hK hI alphaUnit
local notation "Base" => baseField F.phi K hK hI alphaUnit
local notation "baseMap" => localBaseEmbedding F.phi K hK hI alphaUnit

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero



variable (S L0 Delta : Subgroup (Ambient F.phi)) [S.Normal]
  [IsMulCommutative L0] [IsMulCommutative Delta]
  (hLS : L0 ≤ S) (hSD : S ≤ (normal F.phi)) (hDeltaD : Delta ≤ (normal F.phi))
  (hSDelta : S ⊔ Delta = (normal F.phi)) (hnoncomm : ¬ IsMulCommutative S)
  (hc : ∀ l : L0, ∀ d : Delta, Commute (l : (Ambient F.phi)) (d : (Ambient F.phi)))
  (hdisjoint : L0 ⊓ Delta = ⊥) (h : (Ambient F.phi))
  (hhL : h ∈ Subgroup.centralizer (L0 : Set (Ambient F.phi)))
  (hhDelta : h ∈ Subgroup.normalizer (Delta : Set (Ambient F.phi)))
  (hcoset : QuotientGroup.mk' S h = QuotientGroup.mk' S (CyclicAutomorphismRepresentationR14.generatorElement F.phi))
  (n : L0) (hpower : h ^ CyclicNormCarrier.period (normal F.phi) h = (n : (Ambient F.phi)))
  (lam : L0 →* ℂˣ) (hlam : characterField (fun l => (lam l : ℂ)) = K)
  (halphaLower : (Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^
    CyclicNormCarrier.period (normal F.phi) h = lam n)
  (theta : OrdinaryIrreducibleCharacter S)
  (hchiS : ∀ s : S, chi ((normalEquiv F.phi).symm ⟨(s : (Ambient F.phi)), hSD s.property⟩) = theta.character s)
  (hLowerBrauer : BrauerRealisationInput (CyclicNormCarrier.carrier (L0 ⊔ Delta) h))
  (hCentral : Subgroup.centralizer (S : Set (Ambient F.phi)) = ⊥)


include hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint hhL hhDelta hcoset
  hpower hlam halphaLower hchiS hCentral in
private theorem attach_upper (Z : Irr (Ambient F.phi))
    (hZ : ∀ g, Z (SemidirectProduct.inl g) = chi g)
    (hReturn : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : (Ambient F.phi) ⧸ (normal F.phi) →* ℂˣ,
        Irr.galoisConjugate hAmbient tau.val Z = Z.twist (ell.comp (QuotientGroup.mk' (normal F.phi))) ∧
        (ell (generator F.phi) : ℂ) =
          ((tau.val (alphaUnit : cyclotomicClosure) / alphaUnit : cyclotomicClosure) : ℂ)) :
    ∃ Y0 : (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) →* ℂˣ,
      ∃ P0 : CyclotomicMatchedPairData S (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) theta (conjugationImage S),
        P0.alpha.field = K ∧ P0.upperDimension = Z.realization.degree ∧ P0.lowerDimension = 1 ∧
        HEq P0.upper (hAmbient.realise Z.realization).representation ∧
        HEq P0.lower (hLowerBrauer.realise (G2OriginalOddMatchedPairR28.linearIrr Y0).realization).representation := by
  have hZtheta (s : S) : Z (s : (Ambient F.phi)) = theta.character s := by
    let d : (normal F.phi) := ⟨(s : (Ambient F.phi)), hSD s.property⟩
    have he : SemidirectProduct.inl ((normalEquiv F.phi).symm d) = (s : (Ambient F.phi)) :=
      congrArg (fun x : (normal F.phi) => (x : (Ambient F.phi))) ((normalEquiv F.phi).apply_symm_apply d)
    rw [← he, hZ]
    exact hchiS s
  let qSD : (Ambient F.phi) ⧸ S →* (Ambient F.phi) ⧸ (normal F.phi) := QuotientGroup.map S (normal F.phi) (MonoidHom.id (Ambient F.phi)) hSD
  have hDcoset : QuotientGroup.mk' (normal F.phi) h = QuotientGroup.mk' (normal F.phi) (CyclicAutomorphismRepresentationR14.generatorElement F.phi) :=
    congrArg qSD hcoset
  have hgen : Subgroup.zpowers (QuotientGroup.mk' (normal F.phi) h) = ⊤ := by
    rw [hDcoset]
    exact CyclicAutomorphismRepresentationR14.generator_spans_top F.phi
  obtain ⟨Y0, P0, _, _, _, _, hfield, hdim, hdim1, hPR, hPT⟩ :=
    E7OddOriginalCarrierMatchedR54.exists_carrier_matched (normal F.phi) S L0 Delta
      hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint h (CyclicAutomorphismRepresentationR14.generatorElement F.phi) hhL hhDelta hgen hcoset
      n hpower lam K hlam alphaUnit halphaLower Z theta hZtheta hAmbient hLowerBrauer hCentral
      (by
        intro sigma hfix
        have hs : sigma ∈ (IntermediateField.restrict hK).fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff _ sigma).mpr
            ((fixesFieldInCyclotomicClosure_iff hK sigma).mp hfix)
        obtain ⟨ell, hx, hv⟩ := hReturn ⟨sigma, hs⟩
        refine ⟨ell, hx, ?_⟩
        apply Units.ext
        change (ell (generator F.phi) : ℂ) =
          ((CyclotomicKummerCocycle.ratio alphaUnit sigma : cyclotomicClosure) : ℂ)
        rw [CyclotomicKummerCocycle.ratio_val]
        exact hv)
  exact ⟨Y0, P0, hfield, hdim, hdim1, hPR, hPT⟩

/- The toral raw HC data constructs Z; no upper witness is supplied. -/
include hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint hhL hhDelta hcoset
  hpower hlam halphaLower hchiS hCentral
  hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambdaK hchiK hf horder halphaUnit hinv hI models in
theorem exists_toral_original
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hrootOne : alpha ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
      ∃ Y0 : (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) →* ℂˣ,
        ∃ P0 : CyclotomicMatchedPairData S (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) theta (conjugationImage S),
          P0.alpha.field = K ∧ P0.upperDimension = Z.realization.degree ∧ P0.lowerDimension = 1 ∧
          HEq P0.upper (hAmbient.realise Z.realization).representation ∧
          HEq P0.lower (hLowerBrauer.realise (G2OriginalOddMatchedPairR28.linearIrr Y0).realization).representation := by
  obtain ⟨Z, hZ, hReturn⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models)
    (alpha := alpha) hlambda hrootOne hFrobOne
  refine ⟨Z, hZ, ?_⟩
  exact attach_upper (C := C) (F := F) (chi := chi) (K := K) (hK := hK) (alphaUnit := alphaUnit)
    (hAmbient := hAmbient) S L0 Delta hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint h
    hhL hhDelta hcoset n hpower lam hlam halphaLower theta hchiS hLowerBrauer hCentral Z hZ hReturn

/- The group-generic half-integral HC theorem is used at p and m=12 in
the original E7 application; characteristic-two-only R36 is not used. -/
include hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint hhL hhDelta hcoset
  hpower hlam halphaLower hchiS hCentral
  hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hr hrOriginal hm hxi hfull halpha hFrob halphaUnit hinv in
theorem exists_nontoral_original
    (localData : ∀ v : Places F.phi K hK hI alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) H psi f
        (Units.map (baseMap v).toMonoidHom (bK)) (Units.map (baseMap v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi (lambda) thetaH hquot K hlambdaK (baseMap v)))
    (hcompare : ∀ (v : Places F.phi K hK hI alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion
        (finiteAmbient F.phi K hK hI alphaUnit).toAmbient.field_le_closure x) =
          (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j) :
    ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
      ∃ Y0 : (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) →* ℂˣ,
        ∃ P0 : CyclotomicMatchedPairData S (CyclicNormCarrier.carrier (L0 ⊔ Delta) h) theta (conjugationImage S),
          P0.alpha.field = K ∧ P0.upperDimension = Z.realization.degree ∧ P0.lowerDimension = 1 ∧
          HEq P0.upper (hAmbient.realise Z.realization).representation ∧
          HEq P0.lower (hLowerBrauer.realise (G2OriginalOddMatchedPairR28.linearIrr Y0).realization).representation := by
  obtain ⟨Z, hZ, hReturn⟩ := E8UnipotentPhaseGlobalR37.exists_phase_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models) (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq) (r := r) (hr := hr) (a := a) (hrOriginal := hrOriginal) (xi := xi) (alpha := alpha) (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
    localData hcompare
  refine ⟨Z, hZ, ?_⟩
  exact attach_upper (C := C) (F := F) (chi := chi) (K := K) (hK := hK) (alphaUnit := alphaUnit)
    (hAmbient := hAmbient) S L0 Delta hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint h
    hhL hhDelta hcoset n hpower lam hlam halphaLower theta hchiS hLowerBrauer hCentral Z hZ hReturn

end Feit.E7OddRawUpperMatchedR54
