import Feit.CarterConnectedCentreFixedPairR28
import Feit.CarterOriginalPrescribedConstituentFieldR28
import Feit.CyclicLiftInvariantExtensionR31
import Feit.G2SplitOriginalGeometryR31
import Feit.E8RankOneOriginalFullActorR48
import Feit.CoinducedSupportedExtensionR16

/-! The generic per-character HC branch of original E8 split-prime.
All root/BN, Levi, normalized Hecke and parameter data refer to the SAME
original cuspidal pair and constituent. Both NoExceptionalComponents and
G2ParameterParity are explicit: positivity of q-powers alone is insufficient.
The lower extension, field bound and matched pair are constructed from native
parents. FieldRecognition and its geometry lemmas are generic finite-group
APIs despite their historical G2 namespace; no G2-specific source is reused.
The original full positive-field actor, standard proper parabolic and lower
source field are retained. Published source applicability remains precise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8GenericHCOriginalFullActorR48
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
theorem original_generic_hc_full_actor
    (hsource : ∀ l : C.levi J,
      rho.character (lowerAction F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _) l) =
        rho.character l)
    (hproper : C.parabolic base J < ⊤)
    (A : T → IntertwiningMap Rind Rind) (param : T → ℚ)
    (hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
      J hJ rho T hT hlin A param)
    {W0 : Type*} [Group W0] (cs : CoxeterSystem M W0) (a : T → ℕ)
    (hscope : WeylParameterScope cs (Fintype.card k) a param)
    (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (hnoexception : NoExceptionalComponents M)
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
  letI : IsIrreducible rho := hirr
  obtain ⟨Xi, hext⟩ := CyclicLiftInvariantExtensionR31.exists_representation
    F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    f Aut.order (map_one F.phi) (by simpa only [one_pow] using (C.levi J).one_mem)
    rho hirr hsource
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic base J)) (Z)).character =
      (Rind).character := Representation.char_iso
        (FiniteIndexInductionEquiv.equiv (C.parabolic base J) (Z))
  have hoc : characterInnerProduct (chi : G → ℂ) (Rind).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  have hfield := (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) J hJ rho T hT hlin
    A param hfamily cs a hscope hsplit fieldInput (Or.inr ⟨hnoexception, hparity⟩)
    Phi hgenerator chi hoc).2
  obtain ⟨Xhat, U, hX, hinv, hU, hmultiple, hreturn, hmatched⟩ :=
    CarterConnectedCentreFixedPairR28.fixed_pair C hstruct hroot hlevi hconnected
      hproduct htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext
      hAmbient hHP chi hocc
  have hsourceField : (sourceCharacter C J rho hirr).field = characterField rho.character :=
    Irr.field_ofOrdinary _
  obtain ⟨Q0, hAlpha, hUpper, hLower⟩ := hmatched
    (G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot F.phi f Aut)
    (G2SplitOriginalGeometryR31.center_eq_bot F.phi f Aut) hproper
    (by rw [hsourceField]; exact hfield)
  let thetaN := chi.realization.pullbackOfEquiv (normalEquiv F.phi).symm
  let chiN : Irr (normal F.phi) := Irr.ofOrdinary thetaN
  have htraceN : chiN.realization.character = thetaN.character := chiN.realization_character
  let Q1 := Q0.withNormalCharacter chiN.realization htraceN
  have hfull : Function.Surjective (CyclicLiftSourceTransportR14.action F.phi) := by
    rw [G2OriginalIsolatedOddR29.action_eq F.phi f Aut]
    exact Aut.equivalence.surjective
  let Q := E8RankOneOriginalFullActorR48.originalRealization F.phi (C.parabolic base J)
    chiN chi.realization (fun _ => rfl) hfull Q1
  have hAlphaField : Q0.alpha.field = characterField rho.character := by
    rw [hAlpha, CarterOriginalNormalSourceCharacterR25.normalCharacter_field]
  refine ⟨Q, rfl, HEq.rfl, HEq.rfl, ?_, ?_, hAlphaField, ?_⟩
  · exact E8RankOneOriginalFullActorR48.original_parabolic_image
      F.phi (C.parabolic base J) (F.parabolic_map base J)
  · exact heq_of_eq hAlpha
  · change chi.field ≤ Q0.alpha.field
    rw [hAlphaField]
    exact hfield

end Feit.E8GenericHCOriginalFullActorR48
