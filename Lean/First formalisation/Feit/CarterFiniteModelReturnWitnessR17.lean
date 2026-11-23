import Feit.CarterFiniteModelCyclicReturnR16
import Feit.CoefficientResponseDataR18

/-! The actual one-extension return, recorded without expanding a large nested
existential at every later consumer. All fields are constructed from the same
whole-Xi model; no field is an additional background assumption. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelReturnWitnessR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CyclicLiftFiniteCyclotomicModelR16
open CarterOffGammaRawReverseR15 CarterCoefficientIntertwinerR15
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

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
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ) (hcusp : Cuspidal C J ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "M" => model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (M)
local notation "ρK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "ΞK" => FiniteCyclotomicRealisation.representation (M)
local notation "hK" => lower_restriction F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "CP" => CarterOriginalCoefficientPeriodR16.space C (hg) J hJ (ρK)
local instance coinducedScalarComm : SMulCommClass K K CP :=
  smulCommClass_self K CP

local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))


variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

abbrev CoefficientResponse (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP)
    (γ : K ≃+* K) :=
  CoefficientResponseDataR18.Response
    ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
      (carrier F.phi (C.levi J) (C.representative u)))
    (ΞK) E (fun (f : CP) => f.val)
    (fun nu g => transportedLine F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn) r horder (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
      (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) g)) γ

structure ExtensionWitness (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) where
  z : ℚ
  z_positive : 0 < z
  z_square : z ^ 2 = (Fintype.card k : ℚ)
  E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP
  restriction : ∀ g, E (SemidirectProduct.inl g) =
    CarterOriginalCoefficientActionR16.induced C (hg) J hJ (ρK) g
  generator : E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
    CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ (ρK)
      (hBN) (hroot hstruct) F u hu (ΞK) (hK) z
  response : ∀ (γ : K ≃+* K),
    (∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) →
    Nonempty (CoefficientResponse C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl E γ)

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
theorem exists_extension_witness
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    Nonempty (ExtensionWitness C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl) := by
  have he := CarterFiniteModelCyclicReturnR16.exists_extension_return
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hB hpositive r horder hweyl hsquare
  obtain ⟨z, hzpos, hz, E, hE, hgen, hreturn⟩ := he
  refine ⟨{
    z := z
    z_positive := hzpos
    z_square := hz
    E := E
    restriction := hE
    generator := hgen
    response := ?_ }⟩
  intro γ hfield
  obtain ⟨ν, A, AC, hXi, hval, hret⟩ := hreturn γ hfield
  exact ⟨{
    nu := ν
    A := A
    AC := AC
    source_return := hXi
    pointwise_value := hval
    ambient_return := hret }⟩

end Feit.CarterFiniteModelReturnWitnessR17
