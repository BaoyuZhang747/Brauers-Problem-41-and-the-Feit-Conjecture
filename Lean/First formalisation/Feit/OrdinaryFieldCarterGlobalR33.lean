import Feit.OrdinaryFieldCarterIntegralLocalR33
import Feit.OrdinaryFieldOriginalBaseExplicitR33
import Feit.CarterToralLocalCorollaryR29

/-! Actual original toral and non-toral HC callers for the ordinary-f global upper. -/
noncomputable section
namespace Feit.OrdinaryFieldCarterGlobalR33
set_option Elab.async false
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

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hNL hQL
  hocc hchiK hf horder hq hm hxi hfull halpha hFrob halphaUnit hinv in
/-- The original non-toral HC construction supplies every local witness in the
ordinary-f global theorem from its actual raw signed family. -/
theorem exists_nontoral_global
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
    ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient F.phi ⧸ normal F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal F.phi))) ∧
          (ell (generator F.phi) : ℂ) =
            ((tau.val (alphaUnit : cyclotomicClosure) / alphaUnit : cyclotomicClosure) : ℂ) := by
  classical
  have hqC : ((q0 : K) : ℂ) ≠ 0 := by exact_mod_cast q0.ne_zero
  have hxieq : xi = (((bK : Kˣ) : K) : ℂ) / ((q0 : K) : ℂ) ^ a := by
    apply (eq_div_iff (zpow_ne_zero a hqC)).2
    exact hfull.symm
  have hximem : xi ∈ K := by
    rw [hxieq]
    exact K.div_mem ((bK : Kˣ) : K).property (K.pow_mem (q0 : K).property a)
  have hpower : (((alphaUnit : cyclotomicClosure) : ℂ) ^ f) ∈ K := by
    rw [halphaUnit, halpha]
    exact hximem
  apply OrdinaryFieldLocalGlobalUpperR32.exists_returns F.phi K hK hI alphaUnit chi models
    hAmbient p hstruct.2.2.2.2.1.prime f horder hchiK hinv hpower
  intro v hv j hj
  exact (OrdinaryFieldCarterIntegralLocalR33.exists_local
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (hNL := hNL) (hQL := hQL)
    (chi := chi) (hocc := hocc) (K := K) (hlambdaK := hlambdaK) (hchiK := hchiK)
    (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (f := f) (hf := hf) (horder := horder) (bLambda := bLambda) (q0 := q0) (hq := hq)
    (a := a) (xi := xi) (alpha := ((alphaUnit : cyclotomicClosure) : ℂ))
    (m := m) (hm := hm) (hxi := hxi) (hfull := hfull)
    (halpha := by simpa only [halphaUnit] using halpha)
    (UG := UG) (omegaG := omegaG) (hFrob := hFrob)
    (iK := baseMap v) (j := j)
    (hcompat := base_compatibility F.phi K hK hI alphaUnit v (models v) j hj)
    (D := D v hv) (hcompare := hcompare v hv j hj)).1

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL
  hocc hlambdaK hchiK hf horder halphaUnit hinv hI models in
/-- The original toral HC branch yields the same global return with xi=1. -/
theorem exists_toral_global
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hrootOne : alpha ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Z : Irr (Ambient F.phi), (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
      ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
        ∃ ell : Ambient F.phi ⧸ normal F.phi →* ℂˣ,
          Irr.galoisConjugate hAmbient tau.val Z =
            Z.twist (ell.comp (QuotientGroup.mk' (normal F.phi))) ∧
          (ell (generator F.phi) : ℂ) =
            ((tau.val (alphaUnit : cyclotomicClosure) / alphaUnit : cyclotomicClosure) : ℂ) := by
  have hpower : (((alphaUnit : cyclotomicClosure) : ℂ) ^ f) ∈ K := by
    rw [halphaUnit, hrootOne]
    exact K.one_mem
  apply OrdinaryFieldLocalGlobalUpperR32.exists_returns F.phi K hK hI alphaUnit chi models
    hAmbient p hstruct.2.2.2.2.1.prime f horder hchiK hinv hpower
  intro v hv j hj
  exact (CarterToralLocalCorollaryR29.exists_local
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp hAmbient hHP hHL chi hocc hlambda K hlambdaK hchiK
    f horder hf ((alphaUnit : cyclotomicClosure) : ℂ)
    (by simpa only [halphaUnit] using hrootOne) UG omegaG hFrobOne
    (baseMap v) j (base_compatibility F.phi K hK hI alphaUnit v (models v) j hj)).2
end Feit.OrdinaryFieldCarterGlobalR33
