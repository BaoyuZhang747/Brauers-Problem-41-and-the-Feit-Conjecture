import Feit.CarterOriginalPrescribedConstituentFieldR28
import Feit.E7A1D6PrincipalFixedUpperR54
import Feit.FiniteIndexInductionEquiv

/-! Rationality of the SAME occurring principal character from the original
normalized full Hecke algebra and a rational inducing line. The raw Hecke
record is independent of the constituent. It contains no character-field,
range-realization, matched-pair or source-condition conclusion. The precise
algebra-only Geck input is used in its no-exceptional-components branch,
without a square-q assumption. An actual rational constituent model is a
separate construction and is not asserted here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6PrincipalRationalFieldR55
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterOriginalCharacterExtensionR25
open CarterOriginalNormalizedHeckeInputR28 HeckePrescribedSplittingInputR28
open E7A1D6PrincipalFixedUpperR54 (complexLine)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k]
  (J : Finset I) (hJ : J ⊆ b.support) (theta : C.levi J →* ℚˣ)
  (W0 : Type*) [Group W0]

local notation "rho" => linearCharacterRepresentation (complexLine theta)
local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "root" => hroot hstruct
local notation "longest" => allBaseChoices C
local notation "Rind" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ (rho)

/-- Only the original algebra, its literal supported generators and the
precise algebra-only splitting applicability; no constituent is a parameter. -/
structure HeckeData where
  T : Finset (X ⧸ C.rootSpan J)
  hT : ∀ q ∈ T, q ∈ relativeGamma C (hg) (longest) J (rho)
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))
  A : T → IntertwiningMap (Rind) (Rind)
  param : T → ℚ
  hfamily : NormalizedSupportedFamily C (hBN) (root) (hg) (longest)
    J hJ (rho) T hT hlin A param
  cs : CoxeterSystem (CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) T hT hlin) W0
  exponents : T → ℕ
  hscope : WeylParameterScope cs (Fintype.card k) exponents param
  hsplit : PrescribedSplittingInput cs (Fintype.card k) exponents param
  hnoexception : NoExceptionalComponents (CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) T hT hlin)
  hparity : G2ParameterParity (CarterGammaCoxeterPresentationR17.matrix
    C (hBN) (root) (hg) (longest) J (rho) T hT hlin) exponents
  Phi : CoxeterHeckePresentationR2.Algebra ℂ
    (CarterGammaCoxeterPresentationR17.matrix
      C (hBN) (root) (hg) (longest) J (rho) T hT hlin)
    (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
      (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap (Rind) (Rind)
  hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ
    (CarterGammaCoxeterPresentationR17.matrix
      C (hBN) (root) (hg) (longest) J (rho) T hT hlin)
    (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
      (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i

theorem original_principal_rational
    (hproduct : ReducedWordProductSignature C p) (pin : SplitFieldPinning C k)
    (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)
    (data : HeckeData C hstruct hroot hlevi (k := k) J hJ theta W0)
    (chi : Irr G)
    (hocc : characterInnerProduct
      (Representation.ind (Subgroup.subtype (C.parabolic b J))
        (standardInflated C (geo) J hJ (rho))).character
      (chi : G → ℂ) ≠ 0) : chi.field = ⊥ := by
  letI : IsIrreducible (rho) := linearCharacterRepresentation_irreducible _
  have hind : (Representation.ind (Subgroup.subtype (C.parabolic b J))
      (standardInflated C (geo) J hJ (rho))).character = (Rind).character :=
    Representation.char_iso (FiniteIndexInductionEquiv.equiv
      (C.parabolic b J) (standardInflated C (geo) J hJ (rho)))
  have hoc : characterInnerProduct (chi : G → ℂ) (Rind).character ≠ 0 := by
    rw [characterInnerProduct_comm, ← hind]
    exact hocc
  have hfield := (CarterOriginalPrescribedConstituentFieldR28.rational_field_conclusion
    C (hBN) (hproduct hstruct) (root) (hg) pin (longest) J hJ (rho)
    data.T data.hT data.hlin data.A data.param data.hfamily
    data.cs data.exponents data.hscope data.hsplit fieldInput
    (Or.inr ⟨data.hnoexception, data.hparity⟩) data.Phi data.hgenerator chi hoc).2
  have hsource : characterField (rho).character ≤ (⊥ : IntermediateField ℚ ℂ) := by
    apply characterField_le_iff.mpr
    intro l
    have hvalue : (rho).character l = ((theta l : ℚ) : ℂ) := by
      change (OrdinaryIrreducibleCharacter.ofLinearCharacter (complexLine theta)).character l = _
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _
    rw [hvalue]
    exact IntermediateField.mem_bot.mpr ⟨(theta l : ℚ), rfl⟩
  exact le_antisymm (hfield.trans hsource) bot_le

end Feit.E7A1D6PrincipalRationalFieldR55
