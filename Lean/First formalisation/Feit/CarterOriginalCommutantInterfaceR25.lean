import Feit.CarterOriginalFieldCommutantR25

/-! A native interface for the literal original coinduced action and its
group-algebra endomorphism ring. Every structure below is the existing native
structure on a definitionally equal carrier; no realization is chosen. -/
noncomputable section
namespace Feit.CarterOriginalCommutantInterfaceR25
open Representation CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16
open CyclicLiftSourceTransportR14 (lowerHom)

section Native
variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))

abbrev carrier := standardInducedSpace C hgeo J hJ rho

def action : Representation ℂ G (carrier C hgeo J hJ rho) :=
  Representation.coind (Subgroup.subtype (C.parabolic b J))
    (standardInflated C hgeo J hJ rho)

instance actionModuleAddCommGroup :
    AddCommGroup (Representation.asModule (action C hgeo J hJ rho)) :=
  inferInstanceAs (AddCommGroup (carrier C hgeo J hJ rho))

def algebraCarrier : Type _ :=
  Module.End (MonoidAlgebra ℂ G) (Representation.asModule (action C hgeo J hJ rho))

instance algebraRing : Ring (algebraCarrier C hgeo J hJ rho) :=
  inferInstanceAs (Ring (Module.End (MonoidAlgebra ℂ G)
    (Representation.asModule (action C hgeo J hJ rho))))

instance algebraAlgebra : Algebra ℂ (algebraCarrier C hgeo J hJ rho) :=
  inferInstanceAs (Algebra ℂ (Module.End (MonoidAlgebra ℂ G)
    (Representation.asModule (action C hgeo J hJ rho))))

def realization : algebraCarrier C hgeo J hJ rho ≃ₐ[ℂ]
    IntertwiningMap (action C hgeo J hJ rho) (action C hgeo J hJ rho) :=
  AlgEquiv.symm (IntertwiningMap.equivAlgEnd (action C hgeo J hJ rho))
end Native

section Original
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
  (Xi : Representation ℂ (CyclicLiftQuotientR14.carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => CarterOffGammaRawReverseR15.standardGeometry C (hg)
local notation "CP" => carrier C (geo) J hJ rho
local notation "R" => action C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp in
/-- Existing original pointwise centrality gives commutation of the literal
field operator with every endomorphism of the named original action. -/
theorem field_commute
    (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
        C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
          (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)
    (a : IntertwiningMap R R) : Commute (Units.val Q) a.toLinearMap := by
  have hpoint : ∀ x : CP, (Units.val Q) (a x) = a ((Units.val Q) x) :=
    CarterOriginalFieldCommutantR25.commutes C hstruct hroot hlevi hproduct
      htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole a
  exact LinearMap.ext hpoint
end Original

end Feit.CarterOriginalCommutantInterfaceR25
