import Feit.CarterOriginalGeneratorCoefficientReturnR28
import Feit.CarterOriginalNormalizedHeckeInputR28
import Feit.HeckeOriginalProjectorCoefficientFixedR28
import Feit.HeckeOriginalConstituentCoefficientFixedR28
import Feit.ComplexIntegralFixedFieldInputR28

/-! The coefficient-field containment on the SAME original cuspidal induction.
The supported family and its literal Hecke identification are established
Harish-Chandra background; central-idempotent descent is the independent
split-algebra consequence. The source response, generator fixedness, actual
projector and SAME constituent character are deductions. The splitting field
is an arbitrary rational intermediate field of C, not necessarily a number
field. No realization of rho over its value field is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalConstituentFieldR28
set_option Elab.async false
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterOffGammaRawReverseR15 CarterOriginalNormalizedHeckeInputR28

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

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

local notation "R" => CarterOriginalCommutantInterfaceR25.action
  C (standardGeometry C hgeo) J hJ rho
local notation "M" => CarterGammaCoxeterPresentationR17.matrix
  C hBN hroot hgeo longest J rho T hT hlin

variable (A : T → IntertwiningMap
    (CarterOriginalCommutantInterfaceR25.action
      C (standardGeometry C hgeo) J hJ rho)
    (CarterOriginalCommutantInterfaceR25.action
      C (standardGeometry C hgeo) J hJ rho)) (param : T → ℚ)
  (hfamily : NormalizedSupportedFamily C hBN hroot hgeo longest J hJ rho T hT hlin A param)
  (L : IntermediateField ℚ ℂ)

local notation "qL" => (fun i : T => (param i : L))
local notation "qC" => (fun i : T => algebraMap L ℂ (qL i))
local notation "H" => CoxeterHeckePresentationR2.Algebra ℂ M qC

variable (Phi : CoxeterHeckePresentationR2.Algebra ℂ
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i : T => algebraMap L ℂ (param i : L)) ≃ₐ[ℂ]
      IntertwiningMap (CarterOriginalCommutantInterfaceR25.action
      C (standardGeometry C hgeo) J hJ rho)
        (CarterOriginalCommutantInterfaceR25.action
      C (standardGeometry C hgeo) J hJ rho))
  (hgenerator : ∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i : T => algebraMap L ℂ (param i : L)) i) = A i)
  (hdesc : HeckeOriginalProjectorCoefficientFixedR28.SplitCentralIdempotentDescent L ℂ
    (CarterGammaCoxeterPresentationR17.matrix C hBN hroot hgeo longest J rho T hT hlin)
    (fun i : T => (param i : L)))
  (fieldInput : ComplexIntegralFixedFieldInputR28.IntegralFixedElementInput)

include hproduct pin hfamily hgenerator hdesc fieldInput in
/-- Lemma 4.10's arbitrary splitting-field containment on the original
constituent, with only the separately documented independent background. -/
theorem constituent_field_le (chi : Irr G)
    (hocc : Feit.characterInnerProduct (chi : G → ℂ) (R).character ≠ 0) :
    chi.field ≤ characterField rho.character ⊔ L := by
  letI : IsIrreducible chi.realization.representation := chi.realization.irreducible
  have hocc' : Feit.characterInnerProduct chi.realization.representation.character
      (R).character ≠ 0 := by
    change Feit.characterInnerProduct chi.realization.character (R).character ≠ 0
    rw [chi.realization_character]
    exact hocc
  obtain ⟨e, he, hs, hp, heL, hprojector⟩ :=
    HeckeOriginalProjectorCoefficientFixedR28.exists_common_projector
      M qL R Phi chi.realization.representation hdesc hocc'
  letI : IsSimpleRing he.Corner := hs
  apply ComplexIntegralFixedFieldInputR28.character_field_le fieldInput chi
  intro sigma hfixed
  letI : RingHomInvPair sigma.toRingHom sigma.symm.toRingHom :=
    RingHomInvPair.of_ringEquiv sigma
  letI : RingHomInvPair sigma.symm.toRingHom sigma.toRingHom :=
    RingHomInvPair.of_ringEquiv_symm sigma
  have hrho : ∀ l : C.levi J, sigma (rho.character l) = rho.character l := by
    intro l
    exact hfixed ⟨rho.character l,
      (show characterField rho.character ≤ characterField rho.character ⊔ L from le_sup_left)
        (mem_characterField rho.character l)⟩
  obtain ⟨S, AC, hS, hpointwise, hgroup, hnormalized⟩ :=
    CarterOriginalGeneratorCoefficientReturnR28.exists_original_generator_return
      C hBN hproduct hroot hgeo pin longest J hJ rho sigma hrho
  have hscalar : ∀ c : L, sigma (algebraMap L ℂ c) = algebraMap L ℂ c := by
    intro c
    exact hfixed ⟨(c : ℂ),
      (show L ≤ characterField rho.character ⊔ L from le_sup_right) c.property⟩
  have hgen : ∀ i x, AC (Phi (CoxeterHeckePresentationR2.generator ℂ M qC i) x) =
      Phi (CoxeterHeckePresentationR2.generator ℂ M qC i) (AC x) := by
    intro i x
    rw [hgenerator]
    exact hnormalized i (hT i i.property) (A i) (hfamily.1 i)
      (hfamily.2.1 i) (param i) (hfamily.2.2.1 i) (hfamily.2.2.2.1 i) x
  have hE := hprojector sigma AC.toLinearMap hscalar hgen
  have hchi := HeckeOriginalConstituentCoefficientFixedR28.character_fixed_of_projector
    R Phi chi.realization.representation e he hp hocc' sigma AC hgroup hE
  change ∀ g, sigma (chi.realization.character g) = chi.realization.character g at hchi
  simpa only [chi.realization_character] using hchi

#check constituent_field_le

end Feit.CarterOriginalConstituentFieldR28
