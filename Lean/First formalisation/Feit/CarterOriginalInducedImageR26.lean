import Feit.CyclicCommutantEndomorphismR26
import Feit.CarterOriginalInducedProjectorR26
import Feit.CarterOriginalCommutantInterfaceR25

/-! The original field centrality extends every actual normal endomorphism.
Its conjugated range is an ambient subrepresentation of the prescribed
induction; the literal projector equality identifies the same normal image.
No component or primitive occurs in the ambient map. -/
noncomputable section
namespace Feit.CarterOriginalInducedImageR26
open Representation
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CyclicAutomorphismAmbient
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
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
local notation "XiP" => CarterOriginalAmbientCoinductionR25.sourceInflation C (geo) F J hJ Xi
local notation "HP" => carrier F.phi (C.parabolic b J) 1
local notation "Induced" => Representation.ind (Subgroup.subtype (HP)) (XiP)
local notation "IndSpace" => Representation.IndV (Subgroup.subtype (HP)) (XiP)
local notation "NormalInduced" => MonoidHom.comp (Induced) (SemidirectProduct.inl : G →* Ambient F.phi)
local notation "j" => CarterOriginalAmbientInductionR25.inductionEquiv C (geo) F J hJ rho Xi hext

variable (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
  w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
    C hstruct.2.2.2.2.1 (hroot hstruct) (original_geometry C hstruct hroot hlevi) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)

local notation "hcomm" => CarterOriginalCommutantInterfaceR25.field_commute
  C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ rho hirr hcusp Xi hext hwhole
local notation "hcov" => CarterOriginalFieldOperatorR25.field_conjugation C (geo) F J hJ rho Xi hext
local notation "hpow" => CarterOriginalFieldOperatorR25.field_period C (geo) F J hJ rho Xi hext
/-- Conjugate the same normal endomorphism after deriving its ambient stability. -/
def inducedEndomorphism (f : IntertwiningMap R R) : IntertwiningMap (Induced) (Induced) :=
  CyclicCommutantEndomorphismR26.transportedEndomorphism
    F.phi R Q (hcov) (hpow) f ((hcomm) f) (Induced) (j)

/-- The image is ambient-stable by its actual endomorphism construction. -/
def inducedImage (f : IntertwiningMap R R) : Subrepresentation (Induced) :=
  (inducedEndomorphism C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole f).range

theorem inducedEndomorphism_apply (f : IntertwiningMap R R) (x : IndSpace) :
    inducedEndomorphism C hstruct hroot hlevi hproduct htwo hunramified hequal
      hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole f x = (j).symm (f ((j) x)) := rfl

theorem inducedImage_range_map (f : IntertwiningMap R R) :
    (inducedImage C hstruct hroot hlevi hproduct htwo hunramified hequal
      hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole f).toSubmodule.map (j).toLinearMap =
        LinearMap.range f.toLinearMap :=
  CyclicCommutantEndomorphismR26.transported_range_map
    F.phi R Q (hcov) (hpow) f ((hcomm) f) (Induced) (j)

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  (tau : Representation ℂ G U)

/-- The prescribed normal projector image is the underlying ambient image. -/
theorem inducedImage_projector (f : IntertwiningMap R R)
    (hf : f.toLinearMap = IsotypicCharacterProjectorR2.operator tau R) :
    (inducedImage C hstruct hroot hlevi hproduct htwo hunramified hequal
      hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole f).toSubmodule =
        LinearMap.range (IsotypicCharacterProjectorR2.operator tau (NormalInduced)) := by
  apply Submodule.map_injective_of_injective (show Function.Injective (j).toLinearMap from (j).injective)
  exact (inducedImage_range_map C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole f).trans
      ((congrArg LinearMap.range hf).trans
        (CarterOriginalInducedProjectorR26.projector_range_map C (geo) F J hJ rho Xi hext tau).symm)

end Feit.CarterOriginalInducedImageR26
