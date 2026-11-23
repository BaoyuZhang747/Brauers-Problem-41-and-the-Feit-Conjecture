import Feit.CarterStandardNormalizationFamilyR17
import Feit.CarterFiniteModelReturnWitnessR17

/-! One family is fixed before one original ambient extension is chosen.
Every allowed gamma then has one response fixing all members of that family. -/
noncomputable section
open scoped Classical
namespace Feit.CarterFiniteModelFamilyWitnessR17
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


section WithNormal

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]


local notation "Wall" => CarterStandardNormalizationFamilyR17.EligibleWall
  C hstruct hroot hlevi J ρ
local notation "Family" => CarterStandardNormalizationFamilyR17.FamilyData
  C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB

structure FamilyReturn (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) where
  normalizations : Family
  extension : CarterFiniteModelReturnWitnessR17.ExtensionWitness
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl
  response : ∀ (γ : K ≃+* K),
    (∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) →
    ∃ R : CarterFiniteModelReturnWitnessR17.CoefficientResponse
        C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
        r horder hweyl extension.E γ,
      ∀ (a : Wall) (f : CP),
        R.AC ((normalizations.data a).2.2.2.2 f) =
          (normalizations.data a).2.2.2.2 (R.AC f)

end WithNormal

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
theorem exists_simultaneous_return
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    Nonempty (FamilyReturn C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  let family : CarterStandardNormalizationFamilyR17.FamilyData
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB := Classical.choice
    (CarterStandardNormalizationFamilyR17.exists_family_data
      C hstruct hroot hlevi hproduct htwo hunramified hequal
      F J hJ u hu ρ hirr hcusp Ξ hext hB)
  let ext := Classical.choice
    (CarterFiniteModelReturnWitnessR17.exists_extension_witness
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu ρ hirr hcusp Ξ hext hB hpositive r horder hweyl hsquare)
  refine ⟨{ normalizations := family, extension := ext, response := ?_ }⟩
  intro γ hfield
  obtain ⟨R⟩ := ext.response γ hfield
  refine ⟨R, ?_⟩
  intro a f
  exact CarterOriginalStandardWallDataR17.valid_fixed
    C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    a.val
    (CarterStandardNormalizationFamilyR17.eligible_insert C hstruct hroot hlevi J hJ ρ a)
    (CarterStandardNormalizationFamilyR17.eligible_pair C hstruct hroot hlevi J ρ a)
    (family.data a) (family.valid a) γ R.nu R.A R.source_return R.AC R.pointwise_value f

end Feit.CarterFiniteModelFamilyWitnessR17
