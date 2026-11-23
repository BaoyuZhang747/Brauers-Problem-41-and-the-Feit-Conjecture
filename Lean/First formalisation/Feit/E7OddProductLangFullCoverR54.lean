import Feit.E7OddProductLangRawHCR54
import Feit.E7MixedOriginalFullCoverR50

/-! Same product/Lang witnesses and raw HC construction on the original cover.
Both branches first construct ONE upper Z, one product character kappa, one
Lang element b and ONE lower Y. The existing literal field/diagonal lift API
then derives the full actor and transports that same pair to the prescribed
cover character. Actual raw geometry, HC and actor population and all76
exhaustion remain internal; no matched pair or full-image premise is added. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OddProductLangFullCoverR54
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

open EndomorphismFixedPeriodR11 E7OddSameLangSourceGeometryR54
open CyclicComplexPairingR3

variable
    {A N U V W : Type} [Group A] [Group N] [Group U] [Group V] [Group W]
    (sigma : A →* A) (f : ℕ) (hf : 0 < f) [Fintype (fixed sigma f)]
    (coverMap : N →* fixed sigma f) [hNormal : (sourceImage sigma f hf coverMap).Normal]
    (Ccent LP T0 : Subgroup A) [IsMulCommutative LP] [IsMulCommutative T0]
    (hT : T0 ≤ fixed sigma f) (hLP : ∀ l : LP, sigma l.val = l.val)
    (hstable : ∀ c : Ccent, sigma (c : A) ∈ Ccent)
    (hcentral : ∀ c : Ccent, ∀ t : T0, Commute (c : A) (t : A))
    (thetaT : MulAut T0) (htheta : ∀ t : T0, (thetaT t : A) = sigma (t : A))
    (liftC : (Ccent ⊓ fixed sigma f : Subgroup A) →* N)
    (hprojection : ∀ z : (Ccent ⊓ fixed sigma f : Subgroup A),
      coverMap (liftC z) = Subgroup.inclusion inf_le_right z)
    (hLC : LP ≤ Ccent) (hbase : Disjoint LP T0)
    (hgate : coverMap.range ⊔ (Subgroup.inclusion hT).range = ⊤)
    (hnoncomm : ¬ IsMulCommutative (sourceImage sigma f hf coverMap))
    (horder : orderOf (automorphism sigma f hf) = f)
    (coord : U × (V × W) ≃* LP)
    (u : U) (v : V) (w : W)
    (hu : ∀ x : U, x ∈ Subgroup.zpowers u)
    (hv : ∀ x : V, x ∈ Subgroup.zpowers v)
    (hw : ∀ x : W, x ∈ Subgroup.zpowers w)
    (p : ℕ) (hp : 0 < p)
    (hu4 : orderOf u = 4) (hv3 : orderOf v = 3) (hwp : orderOf w = p)
    (alphaUnit : cyclotomicClosureˣ)
    (hphaseTable : ((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) = 1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) : ℂ) = -1 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) : ℂ) = (complexRoot 3 : ℂ) ^ 2 ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) : ℂ) = Complex.I ∨
      (((Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f : ℂˣ) : ℂ) = -Complex.I)
    (lang : ∀ n : LP, ∃ b : A, ∃ hb : b ∈ Ccent, b⁻¹ * sigma^[f] b = (n.val)⁻¹)

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {B : BNSubgroups (fixed sigma f)} (C : RootCoordinates P b B)
  (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : CarterConnectedCentreFixedPairR28.ConnectedCentreWholeReflectionInput
    C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p) (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p) (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (Fraw : FieldAction C pin)
  (hFphi : Fraw.phi = automorphism sigma f hf) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hAmbient : BrauerRealisationInput (Ambient (automorphism sigma f hf)))
  (hHP : BrauerRealisationInput (carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.parabolic b J) 1))
  (hHL : BrauerRealisationInput (carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1))
  (hNL : BrauerRealisationInput
    (Subgroup.subgroupOf (lower (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J)) (carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1)))
  (hQL : letI := lowerNormal (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1 ((OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).levi_map J) (Subgroup.one_mem _)
    BrauerRealisationInput (carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1 ⧸
      Subgroup.subgroupOf (lower (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J)) (carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1)))







variable (chi : Irr (fixed sigma f))
  (hocc : Feit.characterInnerProduct (Representation.ind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C (standardGeometry C (original_geometry C hstruct hroot hlevi))
      J hJ rho)).character (chi : (fixed sigma f) → ℂ) ≠ 0)
  (hlambdaK : (sourceCharacter C J rho hirr).field ≤ (cyclotomicField (Nat.lcm 12 p))) (hchiK : chi.field ≤ (cyclotomicField (Nat.lcm 12 p)))
  {H : Type*} [Group H] [Finite H] (pi : C.levi J →* H) (psi : MulAut H)
  (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) ((OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).levi_map J)
    pi psi (sourceCharacter C J rho hirr) thetaH)
  (bLambda : (sourceCharacter C J rho hirr).fieldˣ)
  (q0 : (cyclotomicField (Nat.lcm 12 p))ˣ) (hq : (q0 : (cyclotomicField (Nat.lcm 12 p))) = (p : (cyclotomicField (Nat.lcm 12 p))) ^ f)
  (r : (cyclotomicField (Nat.lcm 12 p))) (hr : r ≠ 0) (a : ℤ)
  (hrOriginal : (r : ℂ) = ((p : ℝ) ^ ((a : ℝ) / 2) : ℝ))
  (xi alpha : ℂ) (m : ℕ) (hm : 0 < m) (hxi : xi ^ m = 1)
  (hfull : (((bLambda : (sourceCharacter C J rho hirr).field) : ℂ)) = xi * (r : ℂ) ^ f)
  (halpha : alpha ^ f = xi)
  (UG : Set (Irr (fixed sigma f))) (omegaG : UG → ℂ)
  (hFrob : OriginalHarishChandraFrobeniusRootInputR29.Input
    C (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp UG omegaG xi)



variable [FiniteDimensional ℚ (cyclotomicField (Nat.lcm 12 p))] (hK : (cyclotomicField (Nat.lcm 12 p)) ≤ cyclotomicClosure) (hI : Complex.I ∈ (cyclotomicField (Nat.lcm 12 p)))
  (halphaUnit : ((alphaUnit : cyclotomicClosure) : ℂ) = alpha)
  (hinv : ∀ g, chi ((OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi g) = chi g)
  (hcompletion : FinitePlaceGalois.CompletionInput
    (baseField (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit)
    (coefficientField (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit))





attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero




variable (thetaS : OrdinaryIrreducibleCharacter (sourceImage sigma f hf coverMap))
  (hchiS : ∀ s : sourceImage sigma f hf coverMap,
    chi ((normalEquiv (automorphism sigma f hf)).symm
      ⟨(s : LangCarrierGeometryR11.Ambient sigma f hf),
        sourceImage_le_normal sigma f hf coverMap s.property⟩) = thetaS.character s)
  (hH : ∀ (n0 : U × (V × W)) (b0 : A)
    (hLang : b0⁻¹ * sigma^[f] b0 = ((coord n0).val)⁻¹),
    BrauerRealisationInput (CyclicNormCarrier.carrier
      (LangCarrierGeometryR11.lower sigma f hf LP hLP (coord n0) b0 hLang ⊔
        E7DiagonalOriginalTorusActionR44.torus sigma f hf T0 hT)
      (LangCarrierGeometryR11.element sigma f hf LP hLP (coord n0) b0 hLang)))
  (hCentral : Subgroup.centralizer
    (sourceImage sigma f hf coverMap : Set (LangCarrierGeometryR11.Ambient sigma f hf)) = ⊥)


variable {S0 UC : Type} [Group S0] [Fintype S0] [Group UC] [Finite UC]
  (spin : S0 ≃* sourceImage sigma f hf coverMap)
  (C0 : UniversalPerfectCentralCover UC S0) (hS0 : Subgroup.center S0 = ⊥)
  (rho0 : OrdinaryIrreducibleCharacter S0) (chi0 : OrdinaryIrreducibleCharacter UC)
  (htrace : ∀ s : S0, thetaS.character (spin s) = rho0.character s)
  (hcoverTrace : ∀ x : UC, chi0.character x = rho0.character (C0.projection x))
  (fieldS diagonalS : MulAut S0)
  (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm fieldS diagonalS)
  (fieldLift diagonalLift : LangCarrierGeometryR11.Ambient sigma f hf)
  (hfieldLift : ∀ s : S0,
    (spin (fieldS s) : LangCarrierGeometryR11.Ambient sigma f hf) =
      fieldLift * (spin s : LangCarrierGeometryR11.Ambient sigma f hf) * fieldLift⁻¹)
  (hdiagonalLift : ∀ s : S0,
    (spin (diagonalS s) : LangCarrierGeometryR11.Ambient sigma f hf) =
      diagonalLift * (spin s : LangCarrierGeometryR11.Ambient sigma f hf) * diagonalLift⁻¹)

/- Toral branch on the SAME original cover. -/
include htrace hcoverTrace hS0 hform hfieldLift hdiagonalLift
  hT hLP hstable hcentral htheta hprojection hLC hbase hgate hnoncomm horder hu hv hw hp hu4 hv3 hwp hphaseTable lang hchiS hCentral
  hFphi hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hocc hlambdaK hchiK halphaUnit hinv hI hcompletion in
theorem exists_toral_original_full_cover
    (hlambda : ∀ l : C.levi J, sourceCharacter C J rho hirr l = 1)
    (hrootOne : alpha ^ f = 1)
    (hFrobOne : OriginalHarishChandraFrobeniusRootInputR29.Input C
      (standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho hirr hcusp
      UG omegaG 1) :
    ∃ Z : Irr (Ambient (automorphism sigma f hf)),
      (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
    ∃ kappa : U × (V × W) →* ℂˣ,
      (kappa (u, 1, 1) : ℂ) = Complex.I ∧
      kappa (1, v, 1) = complexRoot 3 ∧ kappa (1, 1, w) = complexRoot p ∧
      characterField (fun x => (kappa x : ℂ)) = cyclotomicField (Nat.lcm 12 p) ∧
    ∃ n0 : U × (V × W),
      (n0 = 1 ∨ n0 = (u ^ 2, 1, 1) ∨ n0 = (1, v, 1) ∨
        n0 = (1, v ^ 2, 1) ∨ n0 = (u, 1, 1) ∨ n0 = (u⁻¹, 1, 1)) ∧
      kappa n0 = (Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f ∧
    ∃ b : A, ∃ hb : b ∈ Ccent, ∃ hLang : b⁻¹ * sigma^[f] b = ((coord n0).val)⁻¹,
      let I := LangCarrierGeometryR11.Ambient sigma f hf
      let D := LangCarrierGeometryR11.normal sigma f hf
      let S := sourceImage sigma f hf coverMap
      let L := LangCarrierGeometryR11.lower sigma f hf LP hLP (coord n0) b hLang
      let e := LangCarrierGeometryR11.lowerEquiv sigma f hf LP hLP (coord n0) b hLang
      let Delta := E7DiagonalOriginalTorusActionR44.torus sigma f hf T0 hT
      let h := LangCarrierGeometryR11.element sigma f hf LP hLP (coord n0) b hLang
      let phi : I := SemidirectProduct.inr
        (CyclicAutomorphismAmbient.generatorAut (automorphism sigma f hf))
      let H := CyclicNormCarrier.carrier (L ⊔ Delta) h
      ∃ Y : H →* ℂˣ,
        ∃ P : CyclotomicMatchedPairData S H thetaS (conjugationImage S),
          (∀ z : U × (V × W),
            Y (Subgroup.inclusion (le_sup_left.trans (CyclicNormCarrier.le_carrier _ h)) (e (coord z))) = kappa z) ∧
          (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (CyclicNormCarrier.le_carrier _ h)) d) = 1) ∧
          Y (CyclicNormCarrier.generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit ∧
          P.alpha = E7OddSameCharactersMatchedR54.lowerCharacter S (L ⊔ Delta) h Y ∧
          P.alpha.field = cyclotomicField (Nat.lcm 12 p) ∧
          P.upperDimension = Z.realization.degree ∧ P.lowerDimension = 1 ∧
          HEq P.upper (hAmbient.realise Z.realization).representation ∧
          HEq P.lower ((hH n0 b hLang).realise
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation ∧
          ∃ R0 : CyclotomicMatchedPairRealization UC chi0 chi0.automorphismStabilizer,
            R0.pair.alpha.field = cyclotomicField (Nat.lcm 12 p) := by
  obtain ⟨Z, hZ, kappa, hkI, hk3, hkp, hkfield, n0, htable, hphase,
    b0, hb0, hLang, Y0, P0, hcoord, hdelta, hh, halpha0, hfield, hudim,
    hldim, hupper, hlower⟩ :=
    E7OddProductLangRawHCR54.exists_toral_original_product
    (sigma := sigma) (f := f) (hf := hf) (coverMap := coverMap) (Ccent := Ccent) (LP := LP)
    (T0 := T0) (hT := hT) (hLP := hLP) (hstable := hstable) (hcentral := hcentral) (thetaT := thetaT)
    (htheta := htheta) (liftC := liftC) (hprojection := hprojection) (hLC := hLC) (hbase := hbase) (hgate := hgate)
    (hnoncomm := hnoncomm) (horder := horder) (coord := coord) (u := u) (v := v) (w := w)
    (hu := hu) (hv := hv) (hw := hw) (p := p) (hp := hp) (hu4 := hu4)
    (hv3 := hv3) (hwp := hwp) (alphaUnit := alphaUnit) (hphaseTable := hphaseTable) (lang := lang) (chi := chi)
    (hK := hK) (thetaS := thetaS) (hchiS := hchiS) (hAmbient := hAmbient) (hH := hH) (hCentral := hCentral)
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct)
    (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (Fraw := Fraw)
    (hFphi := hFphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hHP := hHP) (hHL := hHL) (hocc := hocc) (hlambdaK := hlambdaK) (hchiK := hchiK) (UG := UG)
    (omegaG := omegaG) (hI := hI) (halphaUnit := halphaUnit) (hinv := hinv) (hcompletion := hcompletion) (alpha := alpha)
    hlambda hrootOne hFrobOne
  have htop := E7MixedOriginalFullCoverR50.original_action_top spin
    fieldS diagonalS hform fieldLift diagonalLift hfieldLift hdiagonalLift
  refine ⟨Z, hZ, kappa, hkI, hk3, hkp, hkfield, n0, htable, hphase,
    b0, hb0, hLang, Y0, P0, hcoord, hdelta, hh, halpha0, hfield, hudim,
    hldim, hupper, hlower, ?_⟩
  refine ⟨E7MixedOriginalFullCoverR50.original_full_cover spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop, ?_⟩
  exact (E7MixedOriginalFullCoverR50.original_full_cover_lower_field spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop).trans hfield

/- Nontoral branch on the SAME original cover. -/
include htrace hcoverTrace hS0 hform hfieldLift hdiagonalLift
  hT hLP hstable hcentral htheta hprojection hLC hbase hgate hnoncomm horder hu hv hw hp hu4 hv3 hwp hphaseTable lang hchiS hCentral
  hFphi hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hocc hlambdaK hchiK halphaUnit hinv hI hcompletion hNL hQL hq hr hrOriginal hm hxi hfull halpha hFrob in
theorem exists_nontoral_original_full_cover
    (localData : ∀ v : Places (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit,
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion (baseField (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit)) H psi f
        (Units.map ((localBaseEmbedding (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit) v).toMonoidHom ((Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (IntermediateField.inclusion hlambdaK))) bLambda))) (Units.map ((localBaseEmbedding (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit) v).toMonoidHom q0)
        (OriginalAdjointLocalValuesR29.localValues (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) ((OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).levi_map J)
          pi psi ((sourceCharacter C J rho hirr)) thetaH hquot (cyclotomicField (Nat.lcm 12 p)) hlambdaK ((localBaseEmbedding (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit) v)))
    (hcompare : ∀ (v : Places (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit),
      ¬v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) →
      letI : Field (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion v).closure := (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion v).closureField
      letI : CharZero (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion v).closure :=
        charZero_of_injective_ringHom (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion v).coefficientEmbedding.injective
      ∀ (j : cyclotomicClosure →ₐ[ℚ] ((OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion) v).closure),
      (∀ x : (coefficientField (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit), j (IntermediateField.inclusion
        (finiteAmbient (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit).toAmbient.field_le_closure x) =
          ((OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion) v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input ((CyclicLiftQuotientR14.carrier (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi).phi (C.levi J) 1)) ((OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion) v).closure j) :
    ∃ Z : Irr (Ambient (automorphism sigma f hf)),
      (∀ g, Z (SemidirectProduct.inl g) = chi g) ∧
    ∃ kappa : U × (V × W) →* ℂˣ,
      (kappa (u, 1, 1) : ℂ) = Complex.I ∧
      kappa (1, v, 1) = complexRoot 3 ∧ kappa (1, 1, w) = complexRoot p ∧
      characterField (fun x => (kappa x : ℂ)) = cyclotomicField (Nat.lcm 12 p) ∧
    ∃ n0 : U × (V × W),
      (n0 = 1 ∨ n0 = (u ^ 2, 1, 1) ∨ n0 = (1, v, 1) ∨
        n0 = (1, v ^ 2, 1) ∨ n0 = (u, 1, 1) ∨ n0 = (u⁻¹, 1, 1)) ∧
      kappa n0 = (Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit) ^ f ∧
    ∃ b : A, ∃ hb : b ∈ Ccent, ∃ hLang : b⁻¹ * sigma^[f] b = ((coord n0).val)⁻¹,
      let I := LangCarrierGeometryR11.Ambient sigma f hf
      let D := LangCarrierGeometryR11.normal sigma f hf
      let S := sourceImage sigma f hf coverMap
      let L := LangCarrierGeometryR11.lower sigma f hf LP hLP (coord n0) b hLang
      let e := LangCarrierGeometryR11.lowerEquiv sigma f hf LP hLP (coord n0) b hLang
      let Delta := E7DiagonalOriginalTorusActionR44.torus sigma f hf T0 hT
      let h := LangCarrierGeometryR11.element sigma f hf LP hLP (coord n0) b hLang
      let phi : I := SemidirectProduct.inr
        (CyclicAutomorphismAmbient.generatorAut (automorphism sigma f hf))
      let H := CyclicNormCarrier.carrier (L ⊔ Delta) h
      ∃ Y : H →* ℂˣ,
        ∃ P : CyclotomicMatchedPairData S H thetaS (conjugationImage S),
          (∀ z : U × (V × W),
            Y (Subgroup.inclusion (le_sup_left.trans (CyclicNormCarrier.le_carrier _ h)) (e (coord z))) = kappa z) ∧
          (∀ d : Delta, Y (Subgroup.inclusion (le_sup_right.trans (CyclicNormCarrier.le_carrier _ h)) d) = 1) ∧
          Y (CyclicNormCarrier.generator (L ⊔ Delta) h) = Units.map cyclotomicClosure.subtype.toMonoidHom alphaUnit ∧
          P.alpha = E7OddSameCharactersMatchedR54.lowerCharacter S (L ⊔ Delta) h Y ∧
          P.alpha.field = cyclotomicField (Nat.lcm 12 p) ∧
          P.upperDimension = Z.realization.degree ∧ P.lowerDimension = 1 ∧
          HEq P.upper (hAmbient.realise Z.realization).representation ∧
          HEq P.lower ((hH n0 b hLang).realise
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation ∧
          ∃ R0 : CyclotomicMatchedPairRealization UC chi0 chi0.automorphismStabilizer,
            R0.pair.alpha.field = cyclotomicField (Nat.lcm 12 p) := by
  obtain ⟨Z, hZ, kappa, hkI, hk3, hkp, hkfield, n0, htable, hphase,
    b0, hb0, hLang, Y0, P0, hcoord, hdelta, hh, halpha0, hfield, hudim,
    hldim, hupper, hlower⟩ :=
    E7OddProductLangRawHCR54.exists_nontoral_original_product
    (sigma := sigma) (f := f) (hf := hf) (coverMap := coverMap) (Ccent := Ccent) (LP := LP)
    (T0 := T0) (hT := hT) (hLP := hLP) (hstable := hstable) (hcentral := hcentral) (thetaT := thetaT)
    (htheta := htheta) (liftC := liftC) (hprojection := hprojection) (hLC := hLC) (hbase := hbase) (hgate := hgate)
    (hnoncomm := hnoncomm) (horder := horder) (coord := coord) (u := u) (v := v) (w := w)
    (hu := hu) (hv := hv) (hw := hw) (p := p) (hp := hp) (hu4 := hu4)
    (hv3 := hv3) (hwp := hwp) (alphaUnit := alphaUnit) (hphaseTable := hphaseTable) (lang := lang) (chi := chi)
    (hK := hK) (thetaS := thetaS) (hchiS := hchiS) (hAmbient := hAmbient) (hH := hH) (hCentral := hCentral)
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct)
    (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (Fraw := Fraw)
    (hFphi := hFphi) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp)
    (hHP := hHP) (hHL := hHL) (hocc := hocc) (hlambdaK := hlambdaK) (hchiK := hchiK) (UG := UG)
    (omegaG := omegaG) (hI := hI) (halphaUnit := halphaUnit) (hinv := hinv) (hcompletion := hcompletion) (alpha := alpha)
    (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot)
    (bLambda := bLambda) (q0 := q0) (hq := hq) (r := r) (hr := hr) (a := a)
    (hrOriginal := hrOriginal) (xi := xi) (m := m) (hm := hm) (hxi := hxi) (hfull := hfull)
    (halpha := halpha) (hFrob := hFrob)
    localData hcompare
  have htop := E7MixedOriginalFullCoverR50.original_action_top spin
    fieldS diagonalS hform fieldLift diagonalLift hfieldLift hdiagonalLift
  refine ⟨Z, hZ, kappa, hkI, hk3, hkp, hkfield, n0, htable, hphase,
    b0, hb0, hLang, Y0, P0, hcoord, hdelta, hh, halpha0, hfield, hudim,
    hldim, hupper, hlower, ?_⟩
  refine ⟨E7MixedOriginalFullCoverR50.original_full_cover spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop, ?_⟩
  exact (E7MixedOriginalFullCoverR50.original_full_cover_lower_field spin C0 P0
    rho0 chi0 htrace hcoverTrace hS0 htop).trans hfield

end Feit.E7OddProductLangFullCoverR54
