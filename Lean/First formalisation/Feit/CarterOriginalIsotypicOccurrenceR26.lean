import Feit.CommutantIsotypicConclusionR26
import Feit.CarterOriginalCommutantInterfaceR25

/-! Original occurrence specialization through an exact named conclusion.
The original hypotheses, literal field operator and native commutant are retained;
no component, primitive, realization or response is supplied as a new input. -/
noncomputable section
namespace Feit.CarterOriginalIsotypicOccurrenceR26
open Representation PrimitiveIdempotentR2
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => CarterOffGammaRawReverseR15.standardGeometry C (hg)
local notation "CP" => CarterOriginalCommutantInterfaceR25.carrier C (geo) J hJ rho
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
variable (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
  w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
    C hstruct.2.2.2.2.1 (hroot hstruct) (original_geometry C hstruct hroot hlevi) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)

local notation "hcomm" => CarterOriginalCommutantInterfaceR25.field_commute C hstruct hroot hlevi hproduct
  htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole
local notation "hcov" => CarterOriginalFieldOperatorR25.field_conjugation
  C (geo) F J hJ rho Xi hext
local notation "hpow" => CarterOriginalFieldOperatorR25.field_period
  C (geo) F J hJ rho Xi hext
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (tau : Representation ℂ G U) [IsIrreducible tau]

/-- Every occurring constituent has the exact canonical selected-data conclusion. -/
theorem exists_constituent_extension
    (hocc : Feit.characterInnerProduct (R).character tau.character ≠ 0) :
    CommutantIsotypicConclusionR26.ConstituentExtension
      R Q (hcomm) F.phi (hcov) (hpow) tau := by
  letI : FiniteDimensional ℂ CP := inferInstance
  exact CommutantIsotypicConclusionR26.exists_constituent_extension
    R Q (hcomm) F.phi (hcov) (hpow) tau hocc

end Feit.CarterOriginalIsotypicOccurrenceR26
