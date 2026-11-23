import Feit.CarterOriginalConstituentFieldR28
import Feit.HeckePrescribedSplittingInputR28

/-! Lemma 4.10's prescribed fields on the SAME original induced constituent.
The field cardinality is literally card(k), and the matrix and parameters are
the same original relative Hecke presentation. The precise algebra-only
splitting input returns both a split matrix model and central-idempotent
descent. No realization of the source over its character field is assumed.
The original finite-Weyl and G2 parameter interpretation remains explicit.
-/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalPrescribedConstituentFieldR28
set_option Elab.async false
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalNormalizedHeckeInputR28
open HeckePrescribedSplittingInputR28

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (longest : SubsystemLongestChoices C)
  (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
  (T : Finset (X ⧸ C.rootSpan J))
  (hT : ∀ q ∈ T, q ∈ relativeGamma C hgeo longest J rho)
  (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
  (A : T → IntertwiningMap
    (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho)
    (CarterOriginalCommutantInterfaceR25.action C (standardGeometry C hgeo) J hJ rho))
  (param : T → ℚ)
  (hfamily : NormalizedSupportedFamily C hBN hroot hgeo longest J hJ rho T hT hlin A param)
  {W : Type*} [Group W]
  (cs : CoxeterSystem
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin) W)
  (a : T → ℕ)
  (hscope : WeylParameterScope cs (Fintype.card k) a param)
  (hsplit : PrescribedSplittingInput cs (Fintype.card k) a param)
  (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)

local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin
local notation "Lsqrt" => quadraticField (Fintype.card k)

include hproduct pin hfamily hscope hsplit fieldInput in
theorem quadratic_field_conclusion
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap Lsqrt ℂ (param i : Lsqrt)) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap Lsqrt ℂ (param i : Lsqrt)) i) = A i)
    (chi : Irr G) (hocc : Feit.characterInnerProduct (chi : G → ℂ) (R).character ≠ 0) :
    SplitModel Lsqrt M param ∧ chi.field ≤ characterField rho.character ⊔ Lsqrt := by
  obtain ⟨hmodel, hdesc⟩ := (hsplit hscope).1
  refine ⟨hmodel, ?_⟩
  exact CarterOriginalConstituentFieldR28.constituent_field_le
    C hBN hproduct hroot hgeo pin longest J hJ rho T hT hlin A param hfamily
    Lsqrt Phi hgenerator hdesc fieldInput chi hocc

include hproduct pin hfamily hscope hsplit fieldInput in
theorem rational_field_conclusion
    (hrational : IsSquare (Fintype.card k) ∨
      (NoExceptionalComponents M ∧ G2ParameterParity M a))
    (Phi : CoxeterHeckePresentationR2.Algebra ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) ≃ₐ[ℂ] IntertwiningMap R R)
    (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ M
      (fun i : T => algebraMap (⊥ : IntermediateField ℚ ℂ) ℂ
        (param i : (⊥ : IntermediateField ℚ ℂ))) i) = A i)
    (chi : Irr G) (hocc : Feit.characterInnerProduct (chi : G → ℂ) (R).character ≠ 0) :
    SplitModel (⊥ : IntermediateField ℚ ℂ) M param ∧ chi.field ≤ characterField rho.character := by
  obtain ⟨hmodel, hdesc⟩ := (hsplit hscope).2 hrational
  refine ⟨hmodel, ?_⟩
  simpa only [sup_bot_eq] using
    CarterOriginalConstituentFieldR28.constituent_field_le
      C hBN hproduct hroot hgeo pin longest J hJ rho T hT hlin A param hfamily
      (⊥ : IntermediateField ℚ ℂ) Phi hgenerator hdesc fieldInput chi hocc

#check quadratic_field_conclusion
#check rational_field_conclusion

end Feit.CarterOriginalPrescribedConstituentFieldR28
