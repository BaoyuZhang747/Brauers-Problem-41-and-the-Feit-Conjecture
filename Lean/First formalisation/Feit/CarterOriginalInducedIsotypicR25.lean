import Feit.HeckeCommutantAmbientRangeR25
import Feit.CarterOriginalAmbientInductionR25
import Feit.CarterOriginalCommutantInterfaceR25
import Feit.LinearRangeRepresentationTransportR23

/-! The prescribed original component is transported through the actual
induction equivalence. Its ambient image is exactly the ordinary-character
isotypic projector image on the normal restriction of that induction.
All component data and the named extension are retained; hwhole is explicit. -/
noncomputable section
namespace Feit.CarterOriginalInducedIsotypicR25
open Representation PrimitiveIdempotentR2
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
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "CP" => CarterOriginalCommutantInterfaceR25.carrier C (geo) J hJ rho
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
local notation "Eambient" => CarterOriginalFieldOperatorR25.extension C (geo) F J hJ rho Xi hext
local notation "H" => CarterOriginalCommutantInterfaceR25.algebraCarrier C (geo) J hJ rho
local notation "Phi" => CarterOriginalCommutantInterfaceR25.realization C (geo) J hJ rho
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
local notation "Comp" => HeckeCommutantIsotypicTransportR25.componentExtension
  (G := G) (V := CP) («H» := H) R (Phi) Q (hcomm) F.phi (hcov) (hpow)

/-- The inverse of the actual induction equivalence is a normal intertwiner. -/
def normalInverse : IntertwiningMap R (NormalInduced) where
  toLinearMap := (j).symm.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    have h := IntertwiningMap.isIntertwining (Eambient) (Induced)
      (j).symm.toIntertwiningMap (SemidirectProduct.inl g) x
    rw [CarterOriginalFieldOperatorR25.extension_inl] at h
    exact h

local notation "Inverse" => normalInverse C hstruct hroot hlevi F J hJ rho Xi hext

/-- The literal ambient inclusion, transported back to the prescribed induction. -/
def componentMap (e : H) (he : IsIdempotentElem e) :
    IntertwiningMap ((Comp) e he) (Induced) where
  toLinearMap := (j).symm.toLinearMap.comp (LinearMap.range ((Phi) e).toLinearMap).subtype
  isIntertwining' a := by
    apply LinearMap.ext
    intro x
    have hi := HeckeCommutantAmbientRangeR25.component_apply
      (G := G) (V := CP) («H» := H) R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he a x
    change ((Comp) e he a x : CP) = (Eambient) a (x : CP) at hi
    have hj := IntertwiningMap.isIntertwining (Eambient) (Induced)
      (j).symm.toIntertwiningMap a (x : CP)
    exact (congrArg (j).symm hi).trans hj

variable (e : CarterOriginalCommutantInterfaceR25.algebraCarrier C (CarterOffGammaRawReverseR15.standardGeometry C (original_geometry C hstruct hroot hlevi)) J hJ rho) (he : IsIdempotentElem e)
local notation "q" => componentMap C hstruct hroot hlevi hproduct htwo hunramified hequal
  hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he

theorem componentMap_apply (x : LinearMap.range ((Phi) e).toLinearMap) :
    (q) x = (j).symm (x : CP) := rfl

theorem componentMap_injective : Function.Injective (q) :=
  (j).symm.injective.comp Subtype.val_injective

/-- This is an actual ambient subrepresentation of the actual induction. -/
def inducedComponent : Subrepresentation (Induced) := (q).range

local notation "Image" => inducedComponent C hstruct hroot hlevi hproduct htwo hunramified
  hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he
local notation "qinj" => componentMap_injective C hstruct hroot hlevi hproduct htwo hunramified
  hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he

/-- No decomposition is supplied: the injective actual intertwiner gives this equivalence. -/
def componentEquiv : Representation.Equiv ((Comp) e he) (Image).toRepresentation :=
  Representation.Equiv.mk
    (LinearEquiv.ofInjective (q).toLinearMap (qinj))
    (fun a => by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      exact IntertwiningMap.isIntertwining ((Comp) e he) (Induced) (q) a x)

theorem componentEquiv_value (x : LinearMap.range ((Phi) e).toLinearMap) :
    (componentEquiv C hstruct hroot hlevi hproduct htwo hunramified hequal
      hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he x : IndSpace) =
        (j).symm (x : CP) := rfl

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (tau : Representation ℂ G U)

/-- The image is the literal character-projector image, via naturality and explicit preimages. -/
theorem range_eq_projector
    (hprojector : (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau R) :
    (Image).toSubmodule = LinearMap.range
      (IsotypicCharacterProjectorR2.operator tau (NormalInduced)) := by
  have hn := IsotypicCharacterProjectorR2.operator_natural tau R (NormalInduced) (Inverse)
  have hvalue (v : CP) : (Phi) e v = IsotypicCharacterProjectorR2.operator tau R v :=
    congrArg (fun f : IntertwiningMap R R => f v) hprojector
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨y, hy⟩ := v.property
    refine ⟨(j).symm y, ?_⟩
    have h := LinearMap.congr_fun hn y
    change IsotypicCharacterProjectorR2.operator tau (NormalInduced) ((j).symm y) =
      (j).symm (IsotypicCharacterProjectorR2.operator tau R y) at h
    exact h.trans (congrArg (j).symm ((hvalue y).symm.trans hy))
  · rintro ⟨y, rfl⟩
    refine ⟨⟨(Phi) e ((j) y), ⟨(j) y, rfl⟩⟩, ?_⟩
    have h := LinearMap.congr_fun hn ((j) y)
    change IsotypicCharacterProjectorR2.operator tau (NormalInduced) ((j).symm ((j) y)) =
      (j).symm (IsotypicCharacterProjectorR2.operator tau R ((j) y)) at h
    rw [Representation.Equiv.symm_apply_apply] at h
    exact (congrArg (j).symm (hvalue ((j) y))).trans h.symm

/-- The same image is the actual normal isotypic component, with its native module carrier explicit. -/
theorem mem_inducedComponent_iff [IsIrreducible tau]
    (hprojector : (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau R) (x : IndSpace) :
    x ∈ (Image).toSubmodule ↔
      (Representation.asModuleEquiv (NormalInduced)).symm x ∈
        isotypicComponent (MonoidAlgebra ℂ G) (Representation.asModule (NormalInduced)) tau.asModule := by
  letI : FiniteDimensional ℂ IndSpace := Module.Finite.of_injective (j).toLinearMap (j).injective
  rw [range_eq_projector C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he tau hprojector]
  rw [← IsotypicCharacterProjectorR2.range_moduleOperator tau (NormalInduced)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(Representation.asModuleEquiv (NormalInduced)).symm y, ?_⟩
    apply (Representation.asModuleEquiv (NormalInduced)).injective
    exact hy
  · rintro ⟨y, hy⟩
    refine ⟨(Representation.asModuleEquiv (NormalInduced)) y, ?_⟩
    exact congrArg (Representation.asModuleEquiv (NormalInduced)) hy

theorem inducedComponent_character (a : Ambient F.phi) :
    Representation.character (k := ℂ) (V := (Image).toSubmodule) (Image).toRepresentation a =
      Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
        ((Comp) e he) a := by
  exact (congrFun (Representation.char_iso
    (componentEquiv C hstruct hroot hlevi hproduct htwo hunramified hequal
      hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he)) a).symm

/-- The literal induced isotypic character is the derived multiplicity times the one prescribed extension. -/
theorem character_eq_multiple [IsIrreducible tau] [IsSimpleRing he.Corner]
    (pi : he.Corner) (hpi : IsPrimitive pi)
    (hprojector : (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau R)
    (t : Representation.Equiv tau ((Phi) pi.val).range.toRepresentation) (a : Ambient F.phi) :
    Representation.character (k := ℂ) (V := (Image).toSubmodule) (Image).toRepresentation a =
      Feit.characterInnerProduct (R).character tau.character *
        Representation.character (k := ℂ) (V := U)
          (HeckeCommutantIsotypicTransportR25.namedExtension
            R (Phi) Q (hcomm) F.phi (hcov) (hpow) tau e he pi t) a := by
  exact (inducedComponent_character C hstruct hroot hlevi hproduct htwo hunramified hequal
    hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole e he a).trans
      (HeckeCommutantIsotypicTransportR25.component_character
        R (Phi) Q (hcomm) F.phi (hcov) (hpow) tau e he pi hpi hprojector t a)

end Feit.CarterOriginalInducedIsotypicR25
