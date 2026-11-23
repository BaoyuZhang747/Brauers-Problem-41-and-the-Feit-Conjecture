import Feit.OrdinaryFieldCarterGlobalR33
import Feit.E6UnipotentSplitOriginalActorR46

/-! Raw split E6 unipotent HC conclusions on the SAME original graph-field
ambient and covering character. The actual Carter toral/non-toral source
constructs the field extension and its alpha return. Product normalization
then combines it with the precise K-valued graph source and an arbitrary
Malle extension, before any coefficient automorphism is chosen. The native
lower construction derives the matched pair. No normalized upper, field
return, lower character or matched conclusion is a source assumption.
Published family allocation and its thirty-character census remain separate.
-/
noncomputable section
namespace Feit.E6UnipotentSplitHCOriginalR46
set_option Elab.async false
open Representation NumberField IsDedekindDomain
open E6UnipotentSplitOriginalActorR46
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
variable {G : Type u} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
  (a : ℤ)
  (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * ((q0 : K) : ℂ) ^ a)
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


variable {Gamma : Type u} [Group Gamma] [Finite Gamma]
  (action : Subgroup.zpowers F.phi × Gamma →* MulAut G)

include hAmbient hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hm hxi hfull halpha hFrob halphaUnit hinv in
/-- The original non-toral HC construction supplies every local witness in the
ordinary-f global theorem from its actual raw signed family. -/
theorem original_nontoral_matched
    (O : OriginalData F.phi action chi f K alphaUnit)
    (D : ∀ v : Places F.phi K hK hI alphaUnit,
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
    ∃ T : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  obtain ⟨Z,hZ,hReturn⟩ := OrdinaryFieldCarterGlobalR33.exists_nontoral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (f := f) (hf := hf) (horder := horder) (alpha := alpha)
    (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
    (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models)
    (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (bLambda := bLambda) (q0 := q0) (hq := hq) (a := a) (xi := xi)
    (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
    D hcompare
  exact O.finish hK hchiK hAmbient Z hZ hReturn

include hAmbient hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambdaK hchiK hf horder halphaUnit hinv hI models in
/-- The original toral HC branch yields the same global return with xi=1. -/
theorem original_toral_matched
    (O : OriginalData F.phi action chi f K alphaUnit)
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hrootOne : alpha ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ T : CyclotomicMatchedPairRealization O.N O.chiN O.chiN.automorphismStabilizer,
      T.pair.alpha.field = K ∧ T.pair.alpha.degree = 1 := by
  obtain ⟨Z,hZ,hReturn⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (f := f) (hf := hf) (horder := horder) (alpha := alpha)
    (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI)
    (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := models)
    hlambda hrootOne hFrobOne
  exact O.finish hK hchiK hAmbient Z hZ hReturn

end Feit.E6UnipotentSplitHCOriginalR46
