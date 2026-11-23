import Feit.E7OddRawUpperMatchedR54
import Feit.E7MixedOriginalFullCoverR50

/-! Original odd E7 upper/carrier construction on the SAME universal cover.
The two public branches construct their upper and lower before the existing
R50 lift equations derive the full action. No matched pair, full image,
upper character or source conclusion is an input. Actual E7 source/geometry
population and all76 exhaustion remain internal original obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OddRawFullCoverR54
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

universe u
variable {G I X Y : Type u} [Group G] [Fintype G] [Fintype I]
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


variable {S0 U : Type u} [Group S0] [Fintype S0] [Group U] [Finite U]
  (spin : S0 ≃* S) (C0 : UniversalPerfectCentralCover U S0)
  (hS0 : Subgroup.center S0 = ⊥)
  (rho0 : OrdinaryIrreducibleCharacter S0) (chi0 : OrdinaryIrreducibleCharacter U)
  (htrace : ∀ s : S0, theta.character (spin s) = rho0.character s)
  (hcoverTrace : ∀ x : U, chi0.character x = rho0.character (C0.projection x))
  (fieldS diagonalS : MulAut S0)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm fieldS diagonalS)
  (fieldLift diagonalLift : (Ambient F.phi))
  (hfieldLift : ∀ s : S0, (spin (fieldS s) : (Ambient F.phi)) =
    fieldLift * (spin s : (Ambient F.phi)) * fieldLift⁻¹)
  (hdiagonalLift : ∀ s : S0, (spin (diagonalS s) : (Ambient F.phi)) =
    diagonalLift * (spin s : (Ambient F.phi)) * diagonalLift⁻¹)

include htrace hcoverTrace hS0 hform hfieldLift hdiagonalLift hAmbient hLowerBrauer
  hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint hhL hhDelta hcoset
  hpower hlam halphaLower hchiS hCentral
  hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambdaK hchiK hf horder halphaUnit hinv hI models in
theorem exists_toral_full_cover
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hrootOne : alpha ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
      ∃ R0 : CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer,
        R0.pair.alpha.field = K := by
  obtain ⟨Z, hZ, Y0, P0, hfield, _, _, _, _⟩ :=
    E7OddRawUpperMatchedR54.exists_toral_original
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models) (S := S) (L0 := L0) (Delta := Delta) (hLS := hLS) (hSD := hSD) (hDeltaD := hDeltaD) (hSDelta := hSDelta) (hnoncomm := hnoncomm) (hc := hc) (hdisjoint := hdisjoint) (h := h) (hhL := hhL) (hhDelta := hhDelta) (hcoset := hcoset) (n := n) (hpower := hpower) (lam := lam) (hlam := hlam) (halphaLower := halphaLower) (theta := theta) (hchiS := hchiS) (hLowerBrauer := hLowerBrauer) (hCentral := hCentral) (alpha := alpha)
    hlambda hrootOne hFrobOne
  have htop := E7MixedOriginalFullCoverR50.original_action_top spin
    fieldS diagonalS hform fieldLift diagonalLift hfieldLift hdiagonalLift
  let R0 := E7MixedOriginalFullCoverR50.original_full_cover spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop
  refine ⟨Z, hZ, R0, ?_⟩
  exact (E7MixedOriginalFullCoverR50.original_full_cover_lower_field spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop).trans hfield

include htrace hcoverTrace hS0 hform hfieldLift hdiagonalLift hAmbient hLowerBrauer
  hLS hSD hDeltaD hSDelta hnoncomm hc hdisjoint hhL hhDelta hcoset
  hpower hlam halphaLower hchiS hCentral
  hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hr hrOriginal hm hxi hfull halpha hFrob halphaUnit hinv in
theorem exists_nontoral_full_cover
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
      ∃ R0 : CyclotomicMatchedPairRealization U chi0 chi0.automorphismStabilizer,
        R0.pair.alpha.field = K := by
  obtain ⟨Z, hZ, Y0, P0, hfield, _, _, _, _⟩ :=
    E7OddRawUpperMatchedR54.exists_nontoral_original
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models) (S := S) (L0 := L0) (Delta := Delta) (hLS := hLS) (hSD := hSD) (hDeltaD := hDeltaD) (hSDelta := hSDelta) (hnoncomm := hnoncomm) (hc := hc) (hdisjoint := hdisjoint) (h := h) (hhL := hhL) (hhDelta := hhDelta) (hcoset := hcoset) (n := n) (hpower := hpower) (lam := lam) (hlam := hlam) (halphaLower := halphaLower) (theta := theta) (hchiS := hchiS) (hLowerBrauer := hLowerBrauer) (hCentral := hCentral) (alpha := alpha) (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq) (r := r) (hr := hr) (a := a) (hrOriginal := hrOriginal) (xi := xi) (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
    localData hcompare
  have htop := E7MixedOriginalFullCoverR50.original_action_top spin
    fieldS diagonalS hform fieldLift diagonalLift hfieldLift hdiagonalLift
  let R0 := E7MixedOriginalFullCoverR50.original_full_cover spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop
  refine ⟨Z, hZ, R0, ?_⟩
  exact (E7MixedOriginalFullCoverR50.original_full_cover_lower_field spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop).trans hfield

end Feit.E7OddRawFullCoverR54
