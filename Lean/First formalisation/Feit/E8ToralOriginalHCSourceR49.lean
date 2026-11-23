import Feit.E8GenericHCOriginalFullActorR48
import Feit.E8OriginalToralSourceR49

/-! Original E8 toral split-prime branch without E7/E8 centralizer components.
The actual torus dual pairing and original centralizer Weyl/simple-root
identification are explicit source data. The literal toral character is fixed
by positive Frobenius from the same parameter period. The same centralizer
Coxeter matrix supplies the branch classification, transported to the actual
HC relative matrix. G2 parity belongs to the same normalized HC parameters;
it is not inferred merely from positivity. The already checked GenericHC
parent constructs the lower extension and original full-actor matched pair
on the same proper standard P, retaining the exact lower field. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8ToralOriginalHCSourceR49
open Representation CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G : Type} [Group G] [Fintype G]
  {I V W : Type*} [Fintype I]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {P : RootPairing I ℚ V W} [P.IsCrystallographic] [P.IsReduced]
  {base : P.Base} {D : BNSubgroups G} (C : RootCoordinates P base D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hconnected : ConnectedCentreWholeReflectionInput C hstruct hroot hlevi)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (f : ℕ)
  (Aut : G2OriginalIsolatedOddR29.FieldRecognition F.phi f)
  (J : Finset I) (hJ : J ⊆ base.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (T : Finset (V ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C (original_geometry C hstruct hroot hlevi)
    (allBaseChoices C) J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : V ⧸ C.rootSpan J)))
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic base J) 1))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C (hBN) (root) (hg) (longest) J rho T hT hlin

include Aut hconnected hproduct htwo hunramified hequal hG1 hG2 hcusp
  hAmbient hHP in
theorem original_toral_hc_full_actor
    {Normalizer Parameter CI : Type*} [Group Normalizer] [Group Parameter]
    (action : Normalizer →* MulAut (C.levi J))
    (toral : E8OriginalToralSourceR49.Source (Parameter := Parameter) action
      (sourceCharacter C J rho hirr))
    (hp : 0 < p) (hperiod : toral.parameter ^ (p - 1) = 1)
    (hfieldLine : ∀ t l, toral.epsilon (t ^ p) l = toral.epsilon t
      (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l))
    (hproper : C.parabolic base J < ⊤)
    (A : T → IntertwiningMap Rind Rind) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      J hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (centralDictionary : E8OriginalToralSourceR49.CentralizerCoxeterDictionary
      (S' := CI) action (sourceCharacter C J rho hirr) toral cs)
    (hcentral : NoExceptionalComponents centralDictionary.matrix)
    (hparity : G2ParameterParity M a)
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap Rind Rind)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr G)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character
      (chi : G → ℂ) ≠ 0) :
    ∃ Q : CyclotomicMatchedPairRealization G chi.realization chi.realization.automorphismStabilizer,
      Q.ambient = Ambient F.phi ∧ HEq Q.normal (normal F.phi) ∧
      HEq Q.lower (carrier F.phi (C.parabolic base J) 1) ∧
      (Q.lower.subgroupOf Q.normal).map Q.normalEquiv.toMonoidHom = C.parabolic base J ∧
      HEq Q.pair.alpha (CarterOriginalNormalSourceCharacterR25.normalCharacter
        C (geo) F J hJ rho hirr) ∧
      Q.pair.alpha.field = characterField rho.character ∧ chi.field ≤ Q.pair.alpha.field := by
  classical
  have hsource : ∀ l : C.levi J,
      rho.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
        rho.character l :=
    E8OriginalToralSourceR49.original_field_invariant action (sourceCharacter C J rho hirr)
      toral (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _))
      p hp hperiod hfieldLine
  have hnoexception : NoExceptionalComponents M :=
    E8OriginalToralSourceR49.original_no_exceptional_components action
      (sourceCharacter C J rho hirr) toral cs centralDictionary hcentral
  exact E8GenericHCOriginalFullActorR48.original_generic_hc_full_actor
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 F f Aut
    J hJ rho hirr hcusp T hT hlin hAmbient hHP hsource hproper A param hfamily
    cs a hscope hsplit fieldInput hnoexception hparity Phi hgenerator chi hocc

set_option pp.maxSteps 20000 in
#check original_toral_hc_full_actor
end Feit.E8ToralOriginalHCSourceR49
