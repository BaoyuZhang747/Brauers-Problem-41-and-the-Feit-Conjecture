import Feit.E7OddProductLangMatchedR54
import Feit.OrdinaryFieldOriginalConclusionR33
import Feit.E8UnipotentPhaseGlobalR37

/-! The original odd-E7 HC input constructs ONE upper character on the literal
fixed-point field ambient. The passed product/Lang constructor then chooses
ONE lower character and matches it to that upper. No upper character/return,
lower line/carrier or matched-pair conclusion is an input. The original root,
HC, product-coordinate and full-actor populations remain internal obligations.
This uses the group-generic R33/R37 theorems, never the p=2-only R36 caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OddProductLangRawHCR54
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

include hT hLP hstable hcentral htheta hprojection hLC hbase hgate hnoncomm horder hu hv hw hp hu4 hv3 hwp hphaseTable lang hchiS hCentral in

private theorem attach_upper (Z : Irr (Ambient (automorphism sigma f hf)))
    (hZ : ∀ g, Z (SemidirectProduct.inl g) = chi g)
    (hReturn : ∀ tau : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : (Ambient (automorphism sigma f hf)) ⧸ (normal (automorphism sigma f hf)) →* ℂˣ,
        Irr.galoisConjugate hAmbient tau.val Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism sigma f hf)))) ∧
        (ell (generator (automorphism sigma f hf)) : ℂ) =
          ((tau.val (alphaUnit : cyclotomicClosure) / alphaUnit : cyclotomicClosure) : ℂ)) :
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
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation := by
  have hZtheta (s : sourceImage sigma f hf coverMap) :
      Z (s : LangCarrierGeometryR11.Ambient sigma f hf) = thetaS.character s := by
    let d : normal (automorphism sigma f hf) :=
      ⟨(s : LangCarrierGeometryR11.Ambient sigma f hf),
        sourceImage_le_normal sigma f hf coverMap s.property⟩
    have he : SemidirectProduct.inl ((normalEquiv (automorphism sigma f hf)).symm d) =
        (s : LangCarrierGeometryR11.Ambient sigma f hf) :=
      congrArg (fun x : normal (automorphism sigma f hf) => (x : Ambient (automorphism sigma f hf)))
        ((normalEquiv (automorphism sigma f hf)).apply_symm_apply d)
    rw [← he, hZ]
    exact hchiS s
  exact E7OddProductLangMatchedR54.matched_of_original_product_upper
    sigma f hf coverMap Ccent LP T0 hT hLP hstable hcentral thetaT htheta
    liftC hprojection hLC hbase hgate hnoncomm horder coord u v w hu hv hw p hp
    hu4 hv3 hwp alphaUnit hphaseTable lang Z thetaS hZtheta hAmbient hH hCentral
    (by
      intro gamma hfix
      have hs : gamma ∈ (IntermediateField.restrict hK).fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff _ gamma).mpr
          ((fixesFieldInCyclotomicClosure_iff hK gamma).mp hfix)
      obtain ⟨ell, hx, hv⟩ := hReturn ⟨gamma, hs⟩
      refine ⟨ell, hx, ?_⟩
      apply Units.ext
      change (ell (generator (automorphism sigma f hf)) : ℂ) =
        ((CyclotomicKummerCocycle.ratio alphaUnit gamma : cyclotomicClosure) : ℂ)
      rw [CyclotomicKummerCocycle.ratio_val]
      exact hv)

/- Toral HC branch, same literal field action. -/
include hT hLP hstable hcentral htheta hprojection hLC hbase hgate hnoncomm horder hu hv hw hp hu4 hv3 hwp hphaseTable lang hchiS hCentral
  hFphi hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hocc hlambdaK hchiK halphaUnit hinv hI hcompletion in
theorem exists_toral_original_product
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
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation := by
  obtain ⟨Z, hZ, hReturn⟩ := OrdinaryFieldCarterGlobalR33.exists_toral_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi)) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := (cyclotomicField (Nat.lcm 12 p))) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion))
    (alpha := alpha) hlambda hrootOne hFrobOne
  refine ⟨Z, hZ, ?_⟩
  exact attach_upper (sigma := sigma) (f := f) (hf := hf) (coverMap := coverMap)
    (Ccent := Ccent) (LP := LP) (T0 := T0) (hT := hT) (hLP := hLP)
    (hstable := hstable) (hcentral := hcentral) (thetaT := thetaT) (htheta := htheta)
    (liftC := liftC) (hprojection := hprojection) (hLC := hLC) (hbase := hbase)
    (hgate := hgate) (hnoncomm := hnoncomm) (horder := horder) (coord := coord)
    (u := u) (v := v) (w := w) (hu := hu) (hv := hv) (hw := hw) (p := p) (hp := hp)
    (hu4 := hu4) (hv3 := hv3) (hwp := hwp) (alphaUnit := alphaUnit)
    (hphaseTable := hphaseTable) (lang := lang) (chi := chi) (hK := hK)
    (thetaS := thetaS) (hchiS := hchiS) (hAmbient := hAmbient) (hH := hH) (hCentral := hCentral) Z hZ hReturn

/- General half-integral HC branch, same literal field action. -/
include hT hLP hstable hcentral htheta hprojection hLC hbase hgate hnoncomm horder hu hv hw hp hu4 hv3 hwp hphaseTable lang hchiS hCentral
  hFphi hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp hHP hHL hocc hlambdaK hchiK halphaUnit hinv hI hcompletion hNL hQL hq hr hrOriginal hm hxi hfull halpha hFrob in
theorem exists_nontoral_original_product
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
            (G2OriginalOddMatchedPairR28.linearIrr Y).realization).representation := by
  obtain ⟨Z, hZ, hReturn⟩ := E8UnipotentPhaseGlobalR37.exists_phase_global
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi) (hconnected := hconnected) (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2) (F := (OrdinaryFieldOriginalConclusionR33.literalFieldAction C Fraw (automorphism sigma f hf) hFphi)) (J := J) (hJ := hJ) (rho := rho) (hirr := hirr) (hcusp := hcusp) (hAmbient := hAmbient) (hHP := hHP) (hHL := hHL) (chi := chi) (hocc := hocc) (K := (cyclotomicField (Nat.lcm 12 p))) (hlambdaK := hlambdaK) (hchiK := hchiK) (f := f) (hf := hf) (horder := horder) (UG := UG) (omegaG := omegaG) (hK := hK) (hI := hI) (alphaUnit := alphaUnit) (halphaUnit := halphaUnit) (hinv := hinv) (models := (OrdinaryFieldOriginalConclusionR33.originalModels (automorphism sigma f hf) (cyclotomicField (Nat.lcm 12 p)) hK hI alphaUnit hcompletion)) (hNL := hNL) (hQL := hQL) (pi := pi) (psi := psi) (thetaH := thetaH) (hquot := hquot) (bLambda := bLambda) (q0 := q0) (hq := hq) (r := r) (hr := hr) (a := a) (hrOriginal := hrOriginal) (xi := xi) (alpha := alpha) (m := m) (hm := hm) (hxi := hxi) (hfull := hfull) (halpha := halpha) (hFrob := hFrob)
    localData hcompare
  refine ⟨Z, hZ, ?_⟩
  exact attach_upper (sigma := sigma) (f := f) (hf := hf) (coverMap := coverMap)
    (Ccent := Ccent) (LP := LP) (T0 := T0) (hT := hT) (hLP := hLP)
    (hstable := hstable) (hcentral := hcentral) (thetaT := thetaT) (htheta := htheta)
    (liftC := liftC) (hprojection := hprojection) (hLC := hLC) (hbase := hbase)
    (hgate := hgate) (hnoncomm := hnoncomm) (horder := horder) (coord := coord)
    (u := u) (v := v) (w := w) (hu := hu) (hv := hv) (hw := hw) (p := p) (hp := hp)
    (hu4 := hu4) (hv3 := hv3) (hwp := hwp) (alphaUnit := alphaUnit)
    (hphaseTable := hphaseTable) (lang := lang) (chi := chi) (hK := hK)
    (thetaS := thetaS) (hchiS := hchiS) (hAmbient := hAmbient) (hH := hH) (hCentral := hCentral) Z hZ hReturn

end Feit.E7OddProductLangRawHCR54
