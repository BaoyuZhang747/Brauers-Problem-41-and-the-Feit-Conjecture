import Feit.F4InvolutionOriginalHCSourceR44

/-! Exhaust the original two HC supports in either F4 involution series.
The same dual parameter, HC-compatible Jordan bijection and unipotent family
are fixed before choosing a support. Each support carries its actual root,
HC and relative-Weyl source data, without any chosen-character occurrence.
The original chi selects its support from its HC-compatible label; the checked
scalar-product source attachment then gives the original rational relation.
This is conditional on the precise four source specializations, not native
construction of the F4 root or character dictionary. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4InvolutionOriginalSourceCasesR44
open Representation CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)


open F4InvolutionOriginalHCSourceR44

structure HCInputs {G Ddual Uchar : Type} [Group G] [Fintype G]
    [Group Ddual] [Group Uchar] [Fintype Uchar]
    (phi : MulAut G) (p : ℕ) (cls : InvolutionClass) (s : Ddual)
    (series : Ddual → Set (Irr G)) (jordan : Labels cls ≃ series s)
    (unipotent : Labels cls → Irr Uchar) (hc : Bool) where
  I : Type
  X : Type
  Y : Type
  [sourceInstance1 : Fintype I]
  [sourceInstance2 : AddCommGroup X]
  [sourceInstance3 : Module ℚ X]
  [sourceInstance4 : AddCommGroup Y]
  [sourceInstance5 : Module ℚ Y]
  P : RootPairing I ℚ X Y
  [sourceInstance6 : P.IsCrystallographic]
  [sourceInstance7 : P.IsReduced]
  b : P.Base
  D : BNSubgroups G
  C : RootCoordinates P b D
  hstruct : StructuralDomain C p
  hroot : RootTransporterSignature C p
  hlevi : StandardLeviSignature C p
  hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi
  hproduct : ReducedWordProductSignature C p
  htwo : FixedBaseTwoSignature C p
  hunramified : FixedBaseUnramifiedSignature C p
  hequal : FixedBaseEqualDegreeSignature C p
  hG1 : ReducedGeometrySignature C p
  hG2 : AdditiveGeometrySignature C p
  k : Type
  [sourceInstance8 : Field k]
  [sourceInstance9 : Fintype k]
  pin : SplitFieldPinning C k
  F : FieldAction C pin
  hF : F.phi = phi
  J : Finset I
  hJ : J ⊆ b.support
  d : ℕ
  rho : Representation ℂ (C.levi J) (Fin d → ℂ)
  hirr : IsIrreducible rho
  hcusp : Cuspidal C J rho
  hsourceRat : characterField rho.character = ⊥
  hsourceFixed : ∀ l : C.levi J,
    rho.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
      rho.character l
  T : Finset (X ⧸ C.rootSpan J)
  hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))
  hcard : Fintype.card T = 2 ∨ Fintype.card T = 4
  hno6 : ∀ i j : T, (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin) i j ≠ 6
  A : T → IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho)
  param : T → ℚ
  hfamily : NormalizedSupportedFamily C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C))
      J hJ rho T hT hlin A param
  W0 : Type
  [sourceInstance10 : Group W0]
  cs : CoxeterSystem (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin) W0
  a : T → ℕ
  hscope : WeylParameterScope cs (Fintype.card k) a param
  hsplit : PrescribedSplittingInput cs (Fintype.card k) a param
  fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput
  Phi : CoxeterHeckePresentationR2.Algebra ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin)
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho) (CarterOriginalCommutantInterfaceR25.action C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho)
  hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ (CarterGammaCoxeterPresentationR17.matrix
  C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) ((hroot hstruct)) ((original_geometry C hstruct hroot hlevi)) ((allBaseChoices C)) J rho T hT hlin)
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i
  centralInduction : Uchar → ℂ
  weylCharacter : {j : Labels cls // support cls j = hc} → Irr W0
  hscalar : ∀ j, characterInnerProduct
    (Representation.ind (Subgroup.subtype (C.parabolic b J)) ((standardInflated C ((standardGeometry C ((original_geometry C hstruct hroot hlevi)))) J hJ rho))).character
      ((jordan j).val : G → ℂ) =
    characterInnerProduct centralInduction (unipotent j : Uchar → ℂ)
  hcentral : ∀ j (hj : support cls j = hc),
    characterInnerProduct centralInduction (unipotent j : Uchar → ℂ) =
      ((weylCharacter ⟨j,hj⟩).degree : ℂ)

attribute [instance] HCInputs.sourceInstance1 HCInputs.sourceInstance2 HCInputs.sourceInstance3 HCInputs.sourceInstance4 HCInputs.sourceInstance5 HCInputs.sourceInstance6 HCInputs.sourceInstance7 HCInputs.sourceInstance8 HCInputs.sourceInstance9 HCInputs.sourceInstance10

/-- Every original label belongs to one of the two actual HC supports.
The source data are requested only for the selected support. -/
theorem original_involution_relation
    {G Ddual Uchar : Type} [Group G] [Fintype G]
    [Group Ddual] [Group Uchar] [Fintype Uchar]
    (phi : MulAut G) (p : ℕ) (cls : InvolutionClass) (s : Ddual)
    (series : Ddual → Set (Irr G)) (jordan : Labels cls ≃ series s)
    (unipotent : Labels cls → Irr Uchar)
    (data : ∀ hc : Bool, HCInputs phi p cls s series jordan unipotent hc)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (chi : Irr G) (hchi : chi ∈ series s) :
    chi.field = ⊥ ∧
      ∃ Q : CyclotomicMatchedPairRealization G chi.realization
          (CyclicLiftSourceTransportR14.action phi).range,
        Q.pair.alpha.field = ⊥ := by
  classical
  let hc := support cls (jordan.symm ⟨chi,hchi⟩)
  let a := data hc
  letI := a.sourceInstance1
  letI := a.sourceInstance2
  letI := a.sourceInstance3
  letI := a.sourceInstance4
  letI := a.sourceInstance5
  letI := a.sourceInstance6
  letI := a.sourceInstance7
  letI := a.sourceInstance8
  letI := a.sourceInstance9
  letI := a.sourceInstance10
  have hfaith' : Function.Injective (CyclicLiftSourceTransportR14.action a.F.phi) := by
    rw [a.hF]
    exact hfaith
  have h := F4InvolutionOriginalHCSourceR44.original_involution_hc_relation_from_series
    (C := a.C)
    (hstruct := a.hstruct)
    (hroot := a.hroot)
    (hlevi := a.hlevi)
    (hconnected := a.hconnected)
    (hproduct := a.hproduct)
    (htwo := a.htwo)
    (hunramified := a.hunramified)
    (hequal := a.hequal)
    (hG1 := a.hG1)
    (hG2 := a.hG2)
    (F := a.F)
    (J := a.J)
    (hJ := a.hJ)
    (rho := a.rho)
    (hirr := a.hirr)
    (hcusp := a.hcusp)
    (hsourceRat := a.hsourceRat)
    (hsourceFixed := a.hsourceFixed)
    (T := a.T)
    (hT := a.hT)
    (hlin := a.hlin)
    (hcard := a.hcard)
    (hno6 := a.hno6)
    (A := a.A)
    (param := a.param)
    (hfamily := a.hfamily)
    (cs := a.cs)
    (a := a.a)
    (hscope := a.hscope)
    (hsplit := a.hsplit)
    (fieldInput := a.fieldInput)
    (Phi := a.Phi)
    (hgenerator := a.hgenerator)
    (hfaith := hfaith') (hAmbient := hBrauer _) (hHP := hBrauer _)
    (chi := chi) (cls := cls) (hc := hc) (s := s) (series := series)
    (jordan := jordan) (unipotent := unipotent) (centralInduction := a.centralInduction)
    (weylCharacter := a.weylCharacter) (hscalar := a.hscalar) (hcentral := a.hcentral)
    (hchi := hchi) (hselected := rfl)
  rw [a.hF] at h
  exact h

end Feit.F4InvolutionOriginalSourceCasesR44
