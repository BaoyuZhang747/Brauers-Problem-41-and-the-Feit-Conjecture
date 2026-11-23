import Feit.CarterPrincipalFrobeniusRetainedPropertyR23
import Feit.CarterReturnRealizationExistenceR23

/-! One original return and its retained Data, carrying the exact named
compatible-label constituent property. This is a distinct dependent witness
representation. The former expanded existence theorem remains unproved;
no second W or Data is chosen. -/
noncomputable section
open scoped Classical TensorProduct
namespace Feit.CarterPrincipalFrobeniusRetainedWitnessR23
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17
open CyclicLiftFiniteCyclotomicModelR16
open ParabolicLeviProjectionR13
open CarterRelativeActionR14 CarterGammaCoxeterPresentationR17

universe uG

variable {G : Type uG} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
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
  (F : FieldAction C pin) (hpfield : orderOf (p : ZMod 5) = 4)
  (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
  (hcard : Fintype.card k = p ^ f) (hfourField : 4 ∣ f)
  (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi ∅)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)))
  (hweyl : u ^ f = 1)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

local notation "Mdl" => model F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "Kc" => FiniteCyclotomicRealisation.field (Mdl)
local notation "rhoK" => lower F.phi (C.levi ∅) (C.representative u)
  (rho) Xi hext (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => CarterOriginalCoefficientActionR16.induced
  C (hg) ∅ (Finset.empty_subset _) (rhoK)


variable
    (hpositive : Set.MapsTo (relativeEquiv C ∅ u hu)
      (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam))
      (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam)))
    (hwhole : ∀ w : D.W, pairStabilizes C ∅ (linearCharacterRepresentation lam) w ↔
      w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (original_geometry C hstruct hroot hlevi)
        (allBaseChoices C) ∅ (linearCharacterRepresentation lam))

/-- The same dependent W/Data pair with its complete downstream property. -/
def Witness :=
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi ∅) (C.representative u)
      (F.levi_map ∅) (CarterSourceFieldCharacterR15.representative_normalizes
        C (hBN) (hroot hstruct) ∅ u hu)
    Σ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB f
      (CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard) hweyl,
    { data : CarterReturnRealizationDataR22.Data
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
      («rho» := linearCharacterRepresentation lam)
      (hirr := linearCharacterRepresentation_irreducible lam)
      (Xi := Xi) (hext := hext) (hB := hB) (r := f)
      (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
      (hweyl := hweyl) (W := W) //
      CarterPrincipalFrobeniusRetainedPropertyR23.Property
      (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hproduct := hproduct) (F := F) (aRoot := aRoot) (f := f)
      (hFrob := hFrob) (hcard := hcard) (u := u) (hu := hu) (lam := lam)
      (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl) (W := W) (data := data) }

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfourField
  hpositive hwhole in
theorem nonempty_witness
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0}) :
    Nonempty (Witness (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
      (hproduct := hproduct) (F := F) (aRoot := aRoot) (f := f)
      (hFrob := hFrob) (hcard := hcard) (u := u) (hu := hu) (lam := lam)
      (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl)) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi ∅) (C.representative u)
      (F.levi_map ∅) (CarterSourceFieldCharacterR15.representative_normalizes
        C (hBN) (hroot hstruct) ∅ u hu)
  have hsquare : IsSquare (Fintype.card k) := by
    rw [hcard]
    exact (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans hfourField)).isSquare_pow p
  have hcusp : Cuspidal C ∅ (rho) := by
    intro J hJ
    exact (Finset.not_ssubset_empty J hJ).elim
  obtain ⟨⟨W, data⟩⟩ := CarterReturnRealizationExistenceR23.nonempty_return_data
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (J := ∅) (hJ := Finset.empty_subset _) (u := u) (hu := hu)
    («rho» := linearCharacterRepresentation lam)
    (hirr := linearCharacterRepresentation_irreducible lam) (hcusp := hcusp)
    (Xi := Xi) (hext := hext) (hB := hB)
    (hpositive := hpositive) (hwhole := hwhole) (r := f)
    (horder := CarterSimpleFrobeniusOrderR21.orderOf_phi_eq_degree C (hBN)
      (hroot hstruct) (hproduct hstruct) pin F aRoot hFrob hcard)
    (hweyl := hweyl) (hsquare := hsquare)
  refine ⟨⟨W, ⟨data, ?_⟩⟩⟩
  exact CarterPrincipalFrobeniusRetainedPropertyR23.holds
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (hpfield := hpfield) (aRoot := aRoot) (f := f)
    (hFrob := hFrob) (hcard := hcard) (hfourField := hfourField)
    (u := u) (hu := hu) (lam := lam) (hlam := hlam)
    (Xi := Xi) (hext := hext) (hB := hB) (hweyl := hweyl)
    (W := W) (data := data) hBasis hAbsolute

end Feit.CarterPrincipalFrobeniusRetainedWitnessR23
