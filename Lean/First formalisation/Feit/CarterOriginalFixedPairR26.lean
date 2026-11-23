import Feit.CarterOriginalCharacterExtensionR25
import Feit.CarterOriginalNormalSourceCharacterR25
import Feit.CarterOriginalInducedIsotypicR25
import Feit.CyclicOuterFaithfulGeometryR24
import Feit.QuotientCharacterCommonReturnR11

/-! Original fixed-pair assembly on the prescribed Xi and the same selected
component/primitive/extension. The literal induced isotypic image and its
multiplicity are retained. The lower character determines the quotient line,
without character-value cancellation. Only the final matched-pair clause uses
outer faithfulness, centerlessness, properness and field containment.
The original whole-reflection and Brauer inputs remain explicit. -/
noncomputable section
namespace Feit.CarterOriginalFixedPairR26
open Representation PrimitiveIdempotentR2
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

private def normalIntersectionEquiv {A : Type*} [Group A] (N H : Subgroup A) :
    N.subgroupOf H ≃* (N ⊓ H : Subgroup A) where
  toFun x := ⟨x.val.val, x.property, x.val.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Uniqueness comes from the irreducible normal restriction of the SAME
lower character and the actual normal cover, not from a nonzero value. -/
private theorem lower_line_unique {A : Type*} [Group A] [Finite A]
    (N H : Subgroup A) [N.Normal] (hcover : N ⊔ H = ⊤)
    (alpha : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A))
    (Y Z : Irr H)
    (hY : ∀ x : (N ⊓ H : Subgroup A),
      Y (Subgroup.inclusion inf_le_right x) = alpha.character x)
    (a1 a2 : A ⧸ N →* ℂˣ)
    (h1 : Z = Y.twist (a1.comp ((QuotientGroup.mk' N).comp H.subtype)))
    (h2 : Z = Y.twist (a2.comp ((QuotientGroup.mk' N).comp H.subtype))) :
    a1 = a2 := by
  classical
  let U := N.subgroupOf H
  let f : H →* A ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hg : g ∈ N ⊔ H := by rw [hcover]; trivial
    obtain ⟨n, hn, h, hh, hnh⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    refine ⟨⟨h, hh⟩, ?_⟩
    change QuotientGroup.mk' N h = QuotientGroup.mk' N g
    have hnq : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [← hnh, map_mul, hnq, one_mul]
  have hU : U ≤ f.ker := by
    intro h hh
    exact (QuotientGroup.eq_one_iff (h : A)).mpr hh
  let qH : H ⧸ U →* A ⧸ N := QuotientGroup.lift U f hU
  have hqH : Function.Surjective qH :=
    QuotientGroup.lift_surjective_of_surjective U f hf hU
  let theta := Irr.ofOrdinary (alpha.pullbackOfEquiv (normalIntersectionEquiv N H))
  let base : CharacterExtensions U theta := ⟨Y, fun x => hY (normalIntersectionEquiv N H x)⟩
  let l1 := a1.comp qH
  let l2 := a2.comp qH
  have heq : l1 • base = l2 • base := by
    apply CharacterExtensions.ext U theta
    intro h
    rw [CharacterExtensions.smul_apply, CharacterExtensions.smul_apply]
    change (a1 (f h) : ℂ) * Y h = (a2 (f h) : ℂ) * Y h
    have he := congrArg (fun T : Irr H => T h) (h1.symm.trans h2)
    simpa only [f, Irr.twist_apply, MonoidHom.comp_apply] using he
  obtain ⟨l, hl, huniq⟩ := CharacterExtensions.existsUnique_twist U theta base (l2 • base)
  have hline : l1 = l2 := (huniq l1 heq).trans (huniq l2 rfl).symm
  apply MonoidHom.ext
  intro q
  obtain ⟨h, rfl⟩ := hqH q
  exact congrArg (fun a : H ⧸ U →* ℂˣ => a h) hline

local instance responseInvPair (gamma : ℂ ≃+* ℂ) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance responseInvPairSymm (gamma : ℂ ≃+* ℂ) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

variable {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  (hcusp : Cuspidal C J rho)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "CP" => CarterOriginalCommutantInterfaceR25.carrier C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
local notation "H" => CarterOriginalCommutantInterfaceR25.algebraCarrier C (geo) J hJ rho
local notation "Phi" => CarterOriginalCommutantInterfaceR25.realization C (geo) J hJ rho
local notation "line" => transportedLine F.phi (C.levi J) 1
  (F.levi_map J) (Subgroup.one_mem _) (orderOf F.phi) rfl (map_one F.phi)
  (Subgroup.pow_mem (C.levi J) (Subgroup.one_mem _) (orderOf F.phi))

variable (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
  w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
    C hstruct.2.2.2.2.1 (hroot hstruct) (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "hcomm" => CarterOriginalCommutantInterfaceR25.field_commute
  C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
  F J hJ rho hirr hcusp Xi hext hwhole
local notation "hcov" => CarterOriginalFieldOperatorR25.field_conjugation
  C (geo) F J hJ rho Xi hext
local notation "hpow" => CarterOriginalFieldOperatorR25.field_period
  C (geo) F J hJ rho Xi hext
local notation "Comp" => HeckeCommutantIsotypicTransportR25.componentExtension
  R (Phi) Q (hcomm) F.phi (hcov) (hpow)

local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "N" => normal F.phi
local notation "Alpha" => CarterOriginalNormalSourceCharacterR25.normalCharacter
  C (geo) F J hJ rho hirr
local notation "Yhat" => inflatedCharacter C F J hJ rho hirr Xi hext (geo)
local notation "NormalInd" => Representation.ind
  (Subgroup.subtype (C.parabolic b J)) (Z)
local notation "XiP" => CarterOriginalAmbientCoinductionR25.sourceInflation C (geo) F J hJ Xi
local notation "Induced" => Representation.ind (Subgroup.subtype (HP)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (HP)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced)
  (SemidirectProduct.inl : G →* Ambient F.phi)
local notation "Image" => CarterOriginalInducedIsotypicR25.inducedComponent
  C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
  F J hJ rho hirr hcusp Xi hext hwhole

include hproduct htwo hunramified hequal hG1 hG2 hcusp hwhole in
/-- The fixed extension precedes sigma; upper and lower twists use one
compatible gamma and one source response, with the same eta-transported line. -/
theorem exists_fixed_pair (chi : Irr G)
    (hocc : Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) ≠ 0) :
    letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    ∃ (E : Representation ℂ (Ambient F.phi) (Fin chi.realization.dimension → ℂ))
      (hEirr : IsIrreducible E),
      ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧
      (Phi) e = IsotypicCharacterProjectorR2.intertwiner chi.realization.representation R ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
      ∃ t : Representation.Equiv chi.realization.representation
          ((Phi) pi.val).range.toRepresentation,
      let Xhat : Irr (Ambient F.phi) := Irr.ofOrdinary
        { dimension := chi.realization.dimension, representation := E, irreducible := hEirr }
      (∀ g, E (SemidirectProduct.inl g) = chi.realization.representation g) ∧
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers F.phi, ∀ g, chi (a.val g) = chi g) ∧
      (∀ x, (t (E (generatorElement F.phi) x) : CP) = (Units.val Q) (t x : CP)) ∧
      (∀ a, Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
          ((Comp) e he) a = Feit.characterInnerProduct (R).character (chi : G → ℂ) *
            Representation.character (k := ℂ) (V := Fin chi.realization.dimension → ℂ) E a) ∧
      ((Alpha).field = (sourceCharacter C J rho hirr).field) ∧
      ((chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm).field = chi.field) ∧
      (∀ x : (N ⊓ HP : Subgroup (Ambient F.phi)),
        (Yhat) (Subgroup.inclusion inf_le_right x) = (Alpha).character x) ∧
      (∀ x : N, Xhat (x : Ambient F.phi) =
        (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm).character x) ∧
      (∀ x : IndSpace,
        x ∈ ((Image) e he).toSubmodule ↔
          (Representation.asModuleEquiv (NormalInduced)).symm x ∈
            isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalInduced))
              (Representation.asModule chi.realization.representation)) ∧
      (∀ a, Representation.character (k := ℂ) (V := ((Image) e he).toSubmodule)
          ((Image) e he).toRepresentation a =
        Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) * Xhat a) ∧
      (∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field sigma →
        FixesFieldInCyclotomicClosure chi.field sigma →
        ∃ gamma : ℂ ≃+* ℂ,
          (∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ)) ∧
          ∃ nu : carrier F.phi (C.levi J) 1 ⧸
              (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1) →* ℂˣ,
            (∃ A : (Fin d → ℂ) ≃ₛₗ[gamma.toRingHom] (Fin d → ℂ),
              ∀ h x, A (Xi h x) =
                (nu (QuotientGroup.mk'
                  ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
                    Xi h (A x)) ∧
            Irr.galoisConjugate hAmbient sigma Xhat =
              Xhat.twist (((line) nu).comp (QuotientGroup.mk' (normal F.phi))) ∧
            Irr.galoisConjugate hHP sigma
                (inflatedCharacter C F J hJ rho hirr Xi hext (geo)) =
              (inflatedCharacter C F J hJ rho hirr Xi hext (geo)).twist
                (((line) nu).comp ((QuotientGroup.mk' (normal F.phi)).comp
                  (Subgroup.subtype (carrier F.phi (C.parabolic b J) 1)))) ∧
            (∀ a' : Ambient F.phi ⧸ N →* ℂˣ,
              Irr.galoisConjugate hHP sigma (Yhat) =
                (Yhat).twist (a'.comp ((QuotientGroup.mk' N).comp (Subgroup.subtype (HP)))) →
              a' = (line) nu)) ∧
      (Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥ →
        Subgroup.center G = ⊥ → C.parabolic b J < ⊤ →
        chi.field ≤ (sourceCharacter C J rho hirr).field →
        ∃ M : CyclotomicMatchedPairData N HP
            (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm) (conjugationImage N),
          M.alpha = (Alpha) ∧
          (∀ a, (M.upper.character a : ℂ) = Xhat a) ∧
          (∀ h, (M.lower.character h : ℂ) = (Yhat) h)) := by
  classical
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  have hInd : (NormalInd).character = (R).character :=
    Representation.char_iso (FiniteIndexInductionEquiv.equiv (C.parabolic b J) (Z))
  have hoccR : Feit.characterInnerProduct (R).character (chi : G → ℂ) ≠ 0 := by
    rw [← hInd]
    exact hocc
  obtain ⟨E, hEirr, e, he, hs, hprojector, pi, hpi, t,
      hEinl, hXnormal, hinvariant, hgen, hcomponent, hreturn⟩ :=
    CarterOriginalCharacterExtensionR25.exists_character_extension C F J hJ rho hirr Xi hext
      hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2 hcusp hwhole hAmbient hHP
      chi hoccR
  let Xhat : Irr (Ambient F.phi) := Irr.ofOrdinary
    { dimension := chi.realization.dimension, representation := E, irreducible := hEirr }
  have hAlphaField : (Alpha).field = (sourceCharacter C J rho hirr).field :=
    CarterOriginalNormalSourceCharacterR25.normalCharacter_field C (geo) F J hJ rho hirr
  have hThetaField : (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm).field =
      chi.field :=
    (OrdinaryIrreducibleCharacter.pullback_field chi.realization
      (normalEquiv F.phi).symm.toMonoidHom (normalEquiv F.phi).symm.surjective).trans
        (Irr.realization_field chi)
  have hYnormal (x : (N ⊓ HP : Subgroup (Ambient F.phi))) :
      (Yhat) (Subgroup.inclusion inf_le_right x) = (Alpha).character x := by
    change LinearMap.trace ℂ _ ((XiP) (Subgroup.inclusion inf_le_right x)) =
      LinearMap.trace ℂ _ ((Alpha).representation x)
    exact congrArg (LinearMap.trace ℂ _) (CarterOriginalNormalSourceCharacterR25.sourceInflation_normal
      C (geo) F J hJ rho hirr Xi hext x)
  have hXnormal' (x : N) : Xhat (x : Ambient F.phi) =
      (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm).character x := by
    have hx : (SemidirectProduct.inl ((normalEquiv F.phi).symm x) : Ambient F.phi) = x :=
      congrArg (fun n : N => (n : Ambient F.phi)) ((normalEquiv F.phi).apply_symm_apply x)
    calc
      Xhat (x : Ambient F.phi) = Xhat (SemidirectProduct.inl ((normalEquiv F.phi).symm x)) :=
        congrArg Xhat hx.symm
      _ = chi ((normalEquiv F.phi).symm x) := hXnormal _
      _ = (chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm).character x :=
        (congrFun chi.realization_character _).symm
  have himage (x : IndSpace) : x ∈ ((Image) e he).toSubmodule ↔
      (Representation.asModuleEquiv (NormalInduced)).symm x ∈
        isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalInduced))
          (Representation.asModule chi.realization.representation) := by
    letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
    exact CarterOriginalInducedIsotypicR25.mem_inducedComponent_iff
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp
      Xi hext hwhole e he chi.realization.representation hprojector x
  have hmultiple (a : Ambient F.phi) :
      Representation.character (k := ℂ) (V := ((Image) e he).toSubmodule)
        ((Image) e he).toRepresentation a =
      Feit.characterInnerProduct (NormalInd).character (chi : G → ℂ) * Xhat a := by
    rw [hInd]
    exact (CarterOriginalInducedIsotypicR25.inducedComponent_character
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp
      Xi hext hwhole e he a).trans (hcomponent a)
  refine ⟨E, hEirr, e, he, hs, hprojector, pi, hpi, t, hEinl, hXnormal,
    hinvariant, hgen, hcomponent, hAlphaField, hThetaField, hYnormal, hXnormal', himage, hmultiple, ?_, ?_⟩
  · intro sigma hfixLambda hfixChi
    obtain ⟨gamma, hgamma, nu, hA, hX, hY⟩ := hreturn sigma hfixLambda hfixChi
    refine ⟨gamma, hgamma, nu, hA, hX, hY, ?_⟩
    intro a' ha'
    exact lower_line_unique N HP (CyclicLiftQuotientR14.ambient_cover F.phi (C.parabolic b J) 1)
      (Alpha) (Yhat) (Irr.galoisConjugate hHP sigma (Yhat)) hYnormal a' ((line) nu) ha' hY
  · intro houter hcenter hproper hfield
    let theta := chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm
    let geometry := CyclicOuterFaithfulGeometryR24.geometry F.phi houter hcenter
      (C.parabolic b J) 1 (F.parabolic_map b J) (Subgroup.one_mem _) (orderOf F.phi) rfl
      (map_one F.phi) (by simpa only [one_pow] using (C.parabolic b J).one_mem) hproper
    let upper := (hAmbient.realise Xhat.realization).representation
    let lowerRep := (hHP.realise (Yhat).realization).representation
    have hupper (x : N) : (upper.character (x : Ambient F.phi) : ℂ) = theta.character x :=
      ((hAmbient.realise Xhat.realization).affords (x : Ambient F.phi)).trans
        ((congrFun Xhat.realization_character _).trans (hXnormal' x))
    have hlower (x : (N ⊓ HP : Subgroup (Ambient F.phi))) :
        (lowerRep.character ⟨x.val, x.property.2⟩ : ℂ) = (Alpha).character x :=
      ((hHP.realise (Yhat).realization).affords ⟨x.val, x.property.2⟩).trans
        ((congrFun (Irr.realization_character (Yhat)) _).trans (hYnormal x))
    let mu : Subgroup.centralizer (N : Set (Ambient F.phi)) →* cyclotomicClosureˣ := 1
    have hc (x : Subgroup.centralizer (N : Set (Ambient F.phi))) :
        (x : Ambient F.phi) = 1 :=
      CyclicOuterFaithfulGeometryR24.centralizer_eq_one F.phi houter hcenter x x.property
    have huScalar (x : Subgroup.centralizer (N : Set (Ambient F.phi)))
        (v : Fin Xhat.realization.degree → cyclotomicClosure) :
        upper (x : Ambient F.phi) v = (mu x : cyclotomicClosure) • v := by
      rw [hc x, map_one]
      simp only [mu, MonoidHom.one_apply, Units.val_one, one_smul, Module.End.one_apply]
    have hlScalar (x : Subgroup.centralizer (N : Set (Ambient F.phi)))
        (v : Fin (Yhat).realization.degree → cyclotomicClosure) :
        lowerRep ⟨x.val, geometry.centralizer_le x.property⟩ v =
          (mu x : cyclotomicClosure) • v := by
      have hx : (⟨x.val, geometry.centralizer_le x.property⟩ : HP) = 1 := Subtype.ext (hc x)
      rw [hx, map_one]
      simp only [mu, MonoidHom.one_apply, Units.val_one, one_smul, Module.End.one_apply]
    have hreturns (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
        (hfix : FixesFieldInCyclotomicClosure (Alpha).field sigma) :
        Nonempty (CyclotomicCommonReturn N HP upper lowerRep sigma) := by
      have hfixLambda : FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field sigma := by
        rw [← hAlphaField]
        exact hfix
      have hfixChi : FixesFieldInCyclotomicClosure chi.field sigma :=
        fun z hz => hfixLambda z (hfield hz)
      obtain ⟨gamma, hgamma, nu, hA, hX, hY⟩ := hreturn sigma hfixLambda hfixChi
      obtain ⟨ret, hret⟩ := QuotientCharacterCommonReturnR11.exists_common_return
        N HP Xhat (Yhat) hAmbient hHP sigma ((line) nu) hX hY
      exact ⟨ret⟩
    refine ⟨cyclotomicMatchedPairOfRepresentations N HP theta (Alpha) geometry
      upper lowerRep hupper hlower mu huScalar hlScalar hreturns, rfl, ?_, ?_⟩
    · intro a
      exact ((hAmbient.realise Xhat.realization).affords a).trans
        (congrFun Xhat.realization_character a)
    · intro h
      exact ((hHP.realise (Yhat).realization).affords h).trans
        (congrFun (Irr.realization_character (Yhat)) h)

end Feit.CarterOriginalFixedPairR26
