import Feit.SplitDOriginalMatchedR38
import Feit.OrdinaryFieldCarterGlobalR33

/-! Two literal characteristic-two HC applications. Each branch selects its
field extension once from the retained raw HC theorem, then passes that same
extension and its native return equations to the original matched caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalHCCallersR38
open CharacterExtensions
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

variable {S I X Y : Type*} [Group S] [Fintype S] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups S} (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C 2)
  (hroot : RootTransporterSignature C 2) (hlevi : StandardLeviSignature C 2)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C 2) (htwo : FixedBaseTwoSignature C 2)
  (hunramified : FixedBaseUnramifiedSignature C 2) (hequal : FixedBaseEqualDegreeSignature C 2)
  (hG1 : ReducedGeometrySignature C 2) (hG2 : AdditiveGeometrySignature C 2)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rhoHC : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rhoHC) (hcusp : Cuspidal C J rhoHC)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier F.phi (C.levi J) 1))
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))
  (hQL : letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier F.phi (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower F.phi (C.levi J)) (carrier F.phi (C.levi J) 1)))

local notation "K4" => cyclotomicField 4
local notation "hK4" => cyclotomicField_le_closure (by decide : 0 < 4)
local notation "hI4" =>
  mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one
local notation "geo" => standardGeometry C (original_geometry C hstruct hroot hlevi)
local notation "lambda" => sourceCharacter C J rhoHC hirr
local notation "HL" => carrier F.phi (C.levi J) 1

variable (chi : Irr S) (hchi : chi.field = ⊥)
  (hocc : Feit.characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC)).character (chi : S → ℂ) ≠ 0)
  (hlambdaK : ((sourceCharacter C J rhoHC hirr)).field ≤ (cyclotomicField 4))
  (f : ℕ) (hf : 0 < f) (horder : orderOf F.phi = f)
  (alphaC : ℂ) (alphaUnit : cyclotomicClosureˣ)
  (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alphaC)
  (hinvF : ∀ s, chi (F.phi s) = chi s)
  (models : Models F.phi (cyclotomicField 4) (cyclotomicField_le_closure (by decide : 0 < 4)) (mem_cyclotomicField_of_pow_eq_one Complex.isPrimitiveRoot_I.pow_eq_one) alphaUnit)
  (UG : Set (Irr S)) (omegaG : UG → ℂ)

variable [IsSimpleGroup S] (hnonabelian : ¬ IsMulCommutative S)
  (Gamma : Subgroup (Equiv.Perm (Fin 3)))
  (rho : Subgroup.zpowers F.phi × Gamma →* MulAut S)
  (hfieldAction : ∀ z : Subgroup.zpowers F.phi, rho (z, 1) = (z : MulAut S))
  (A : Subgroup (MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers F.phi × Gamma) ≃* A)
  (hE : ∀ s : S, (E (SemidirectProduct.inl s) : MulAut S) = MulAut.conj s)

local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i1" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers F.phi)) (1 : Subgroup.zpowers F.phi →* Gamma))
local notation "G" => MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma)
local notation "rhoG" => rho.comp G
local notation "i2" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0)) G
local notation "E1" => MonoidHom.range i1
local notation "E2" => MonoidHom.range i2
local notation "B1" => quotientPreimage N E1
local notation "B2" => quotientPreimage N E2

variable (theta : Irr (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)))
  (htheta : ∀ n : (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)), theta n = chi (E.symm (n : A)).left)
  (X0 : CharacterExtensions (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) theta)
  (hA : BrauerRealisationInput A)
  (hB1 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers F.phi)) (1 : Subgroup.zpowers F.phi →* Gamma)))))) (hB2 : BrauerRealisationInput (quotientPreimage (MonoidHom.ker (SemidirectProduct.rightHom.comp E.symm.toMonoidHom)) (MonoidHom.range (MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm (QuotientGroup.quotientKerEquivOfSurjective (SemidirectProduct.rightHom.comp E.symm.toMonoidHom) (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)))) (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))))))
  (hMiddle : BrauerRealisationInput (S3SemidirectParityR11.middle Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma)))))
  (hinvG : ∀ g : Gamma, ∀ s : S, chi ((rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) g s) = chi s)
  (hloc : ∀ T : Subgroup Gamma, Nat.card T = 2 →
    ∃ W : Irr (S ⋊[S3SemidirectParityR11.restrictedAction Gamma (rho.comp (MonoidHom.prod (1 : Gamma →* Subgroup.zpowers F.phi) (MonoidHom.id Gamma))) T] T),
      W.field = ⊥ ∧ ∀ s : S, W (SemidirectProduct.inl s) = chi s)
  (u x : S) (hu : orderOf u = 4) (hfu : F.phi u = u) (hx : Commute x u)
  (hgu : ∀ g : Gamma, rho (1, g) u = u)
  (hgx : ∀ g : Gamma, rho (1, g) x = x)

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP hHL
  hocc hlambdaK hchi hf horder halphaUnit hinvF models hnonabelian hfieldAction hE
  htheta hA hB1 hB2 hMiddle hinvG hloc hu hfu hx hgu hgx in
/-- The toral source selects Z once, then the same original full-inertia pair. -/
theorem matched_from_toral_source
    (hlambda : ∀ l : C.levi J, lambda l = 1)
    (hrootOne : alphaC ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input
      C geo J hJ rhoHC hirr hcusp UG omegaG 1)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ (0 : ℕ))) :
    let uA := E (SemidirectProduct.inl u)
    let L := Subgroup.zpowers uA
    let h := E ⟨x, (CyclicAutomorphismAmbient.generatorAut F.phi, 1)⟩
    let j : Gamma →* A := E.toMonoidHom.comp (SemidirectProduct.inr.comp G)
    let H := CyclicNormCarrier.carrier L h ⊔ j.range
    ∃ ell : A ⧸ N →* ℂˣ,
      let R := (hA.realise (ell • X0).val.realization).representation
      ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData N H theta.realization
        (conjugationImage N),
        Nat.card (N ⊓ H : Subgroup A) = 4 ∧ IsCyclic (N ⊓ H : Subgroup A) ∧
        P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
        P.alpha.field = cyclotomicField 4 ∧
        P.upperDimension = (ell • X0).val.realization.degree ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  classical
  obtain ⟨Z, hZ, hreturns⟩ :=
    OrdinaryFieldCarterGlobalR33.exists_toral_global
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (J := J) (hJ := hJ) (rho := rhoHC) (hirr := hirr) (hcusp := hcusp)
      (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
      (chi := chi) (hocc := hocc) (K := K4) (hlambdaK := hlambdaK)
      (hchiK := by rw [hchi]; exact bot_le)
      (f := f) (hf := hf) (horder := horder)
      (alpha := alphaC) (UG := UG) (omegaG := omegaG)
      (hK := hK4) (hI := hI4) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit)
      (hinv := hinvF) (models := models)
      (hlambda := hlambda) (hrootOne := hrootOne) (hFrobOne := hFrobOne)
  exact SplitDOriginalMatchedR38.matched_from_native_field
    hnonabelian F.phi Gamma rho hfieldAction A E hE chi hchi theta htheta X0
    Z hZ alphaUnit hAmbient hA hB1 hB2 hMiddle hinvG hloc hreturns
    u x hu hfu hx hgu hgx f 0 horder hword
    (by rw [halphaUnit, hrootOne, pow_zero])

variable {H : Type*} [Group H] [Finite H]
  (pi : C.levi J →* H) (psi : MulAut H) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input F.phi (C.levi J) (F.levi_map J)
    pi psi (sourceCharacter C J rhoHC hirr) thetaH)
  (bLambda : ((sourceCharacter C J rhoHC hirr)).fieldˣ) (q0 : (cyclotomicField 4)ˣ) (hq : (q0 : (cyclotomicField 4)) = (2 : (cyclotomicField 4)) ^ f)
  (a : ℤ) (xi : ℂ) (hxi : xi ^ 2 = 1)
  (hfull : (((bLambda : ((sourceCharacter C J rhoHC hirr)).field) : ℂ)) = xi * ((q0 : (cyclotomicField 4)) : ℂ) ^ a)
  (halpha : alphaC ^ f = xi)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rhoHC hirr hcusp UG omegaG xi)

local notation "bK" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda
local notation "Coeff" => coefficientField F.phi K4 hK4 hI4 alphaUnit
local notation "Base" => baseField F.phi K4 hK4 hI4 alphaUnit
local notation "baseMap" => localBaseEmbedding F.phi K4 hK4 hI4 alphaUnit

include hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hAmbient hHP hHL hNL hQL hq hxi hfull halpha hFrob
  hocc hlambdaK hchi hf horder halphaUnit hinvF models hnonabelian hfieldAction hE
  htheta hA hB1 hB2 hMiddle hinvG hloc hu hfu hx hgu hgx in
/-- The signed family at the same ordinary period f selects Z once. -/
theorem matched_from_nontoral_source
    (D : ∀ v : Places F.phi K4 hK4 hI4 alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) H psi f
        (Units.map (baseMap v).toMonoidHom (bK)) (Units.map (baseMap v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues F.phi (C.levi J) (F.levi_map J)
          pi psi (lambda) thetaH hquot K4 hlambdaK (baseMap v)))
    (hcompare : ∀ (v : Places F.phi K4 hK4 hI4 alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ vE : Coeff, j (IntermediateField.inclusion
        (finiteAmbient F.phi K4 hK4 hI4 alphaUnit).toAmbient.field_le_closure vE) =
          (models v).coefficientEmbedding vE) →
      CyclotomicVirtualTraceComparisonInputR29.Input (HL) (models v).closure j)
    (n : ℕ) (hxiI : xi = Complex.I ^ n)
    (hword : TrialityUnipotentNormCarrierR32.word F.phi x ^ f =
      SemidirectProduct.inl (u ^ n)) :
    let uA := E (SemidirectProduct.inl u)
    let L := Subgroup.zpowers uA
    let h := E ⟨x, (CyclicAutomorphismAmbient.generatorAut F.phi, 1)⟩
    let j : Gamma →* A := E.toMonoidHom.comp (SemidirectProduct.inr.comp G)
    let H := CyclicNormCarrier.carrier L h ⊔ j.range
    ∃ ell : A ⧸ N →* ℂˣ,
      let R := (hA.realise (ell • X0).val.realization).representation
      ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData N H theta.realization
        (conjugationImage N),
        Nat.card (N ⊓ H : Subgroup A) = 4 ∧ IsCyclic (N ⊓ H : Subgroup A) ∧
        P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
        P.alpha.field = cyclotomicField 4 ∧
        P.upperDimension = (ell • X0).val.realization.degree ∧ HEq P.upper R ∧
        P.lowerDimension = 1 ∧ HEq P.lower (CyclotomicLinearCharacter.representation Y) := by
  classical
  obtain ⟨Z, hZ, hreturns⟩ :=
    OrdinaryFieldCarterGlobalR33.exists_nontoral_global
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo)
      (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
      (F := F) (J := J) (hJ := hJ) (rho := rhoHC) (hirr := hirr) (hcusp := hcusp)
      (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL)
      (chi := chi) (hocc := hocc) (K := K4) (hlambdaK := hlambdaK)
      (hchiK := by rw [hchi]; exact bot_le)
      (f := f) (hf := hf) (horder := horder)
      (alpha := alphaC) (UG := UG) (omegaG := omegaG)
      (hK := hK4) (hI := hI4) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit)
      (hinv := hinvF) (models := models)
      (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH)
      (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq)
      (a := a) (xi := xi) (m := 2) (hm := by decide) (hxi := hxi)
      (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
      (D := D) (hcompare := hcompare)
  exact SplitDOriginalMatchedR38.matched_from_native_field
    hnonabelian F.phi Gamma rho hfieldAction A E hE chi hchi theta htheta X0
    Z hZ alphaUnit hAmbient hA hB1 hB2 hMiddle hinvG hloc hreturns
    u x hu hfu hx hgu hgx f n horder hword
    (by rw [halphaUnit, halpha, hxiI])

end Feit.SplitDOriginalHCCallersR38
