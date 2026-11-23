import Feit.E8GenericHCOriginalFullActorR48
import Feit.E8SplitPrimeRelativeTypesR48
import Feit.E8OriginalCentralTwistR49

/-! The original non-toral E8 split-prime HC source join. The cuspidal
representation rho below is lambda=epsilon_t*u on the SAME original Levi.
Published central-series covariance and disjointness derive fixation of t,
then cancellation derives the actual relative stabilizer inclusion inside
one normalizer/Levi quotient. Its Coxeter-carrier identification yields the
injection needed by the finite-order exclusion. Positive-field invariance
of lambda is derived from parameter order dividing p-1, Frobenius naturality
of the SAME central linear factor and fixation of the SAME unipotent factor. The native HC parent then
constructs the full-actor matched conclusion on the original proper parabolic.
Actual G2 parameter parity remains separate from positive parameter powers.
Original normalizer/Levi, central-series, relative-Coxeter and published Weyl
order interpretations are precise cited inputs, not reconstructed theory. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8NonToralOriginalHCSourceR49
open Representation CyclicAutomorphismAmbient
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterConnectedCentreFixedPairR28 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28 E8OriginalCentralTwistR49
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
theorem original_nontoral_hc_full_actor
    {Normalizer Parameter : Type*} [Group Normalizer] [Finite Normalizer] [Group Parameter]
    (action : Normalizer →* MulAut (C.levi J))
    (unipotent : Irr (C.levi J))
    (twistSource : Source (T := Parameter) action (sourceCharacter C J rho hirr) unipotent)
    (LeviKernel : Subgroup Normalizer) [LeviKernel.Normal]
    (hp : 0 < p) (hperiod : twistSource.parameter ^ (p - 1) = 1)
    (hfieldLine : ∀ t l, twistSource.epsilon (t ^ p) l = twistSource.epsilon t
      (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l))
    (hunipotent : ∀ l : C.levi J,
      unipotent (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
        unipotent l)
    (hproper : C.parabolic base J < ⊤)
    (A : T → IntertwiningMap Rind Rind) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      J hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (relativeIdentification : W0 ≃* relativeWeyl action LeviKernel (sourceCharacter C J rho hirr))
    (componentInput : E8SplitPrimeRelativeTypesR48.ComponentSubgroupInput cs)
    (hrelativeOrder : Nat.card (relativeWeyl action LeviKernel unipotent) = 1152 ∨
      Nat.card (relativeWeyl action LeviKernel unipotent) = 12 ∨
      Nat.card (relativeWeyl action LeviKernel unipotent) = 2)
    (hE7 : Nat.card CoxeterMatrix.E₇.Group = 2903040)
    (hE8 : Nat.card CoxeterMatrix.E₈.Group = 696729600)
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
    original_field_invariant_of_parameter_power action (sourceCharacter C J rho hirr)
      unipotent twistSource
      (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _))
      p hp hperiod hfieldLine hunipotent
  have hnoexception : NoExceptionalComponents M :=
    E8SplitPrimeRelativeTypesR48.original_no_exceptional_components cs componentInput
      (nativeRelativeEmbedding action (sourceCharacter C J rho hirr) unipotent LeviKernel
        twistSource relativeIdentification)
      (nativeRelativeEmbedding_injective action (sourceCharacter C J rho hirr) unipotent
        LeviKernel twistSource relativeIdentification) hrelativeOrder hE7 hE8
  exact E8GenericHCOriginalFullActorR48.original_generic_hc_full_actor
    C hstruct hroot hlevi hconnected hproduct htwo hunramified hequal hG1 hG2 F f Aut
    J hJ rho hirr hcusp T hT hlin hAmbient hHP hsource hproper A param hfamily
    cs a hscope hsplit fieldInput hnoexception hparity Phi hgenerator chi hocc

#check original_nontoral_hc_full_actor
end Feit.E8NonToralOriginalHCSourceR49
