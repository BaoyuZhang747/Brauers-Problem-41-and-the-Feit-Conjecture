import Feit.CarterOriginalStandardWallDataR17

/-! Actual normalization data for every eligible original standard wall.
The family is constructed before choosing any ambient extension or gamma. -/
noncomputable section
open scoped Classical
namespace Feit.CarterStandardNormalizationFamilyR17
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



def EligibleWall :=
  {a : I // a ∈ b.support ∧ a ∉ J ∧
    ∃ hi : insert a J ⊆ b.support,
      pairStabilizes C J ρ (standardWall C (standardLongest C (allBaseChoices C)) J a) ∧
      unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi) b J a hi ρ}

local notation "Wall" => EligibleWall C hstruct hroot hlevi J ρ
local notation "ND" => CarterOriginalStandardWallDataR17.NormalizationData
  C hstruct hroot hlevi F J hJ u ρ hirr Ξ hext hB

include hJ in
theorem eligible_insert (a : Wall) : insert a.val J ⊆ b.support :=
  Finset.insert_subset_iff.mpr ⟨a.property.1, hJ⟩

theorem eligible_pair (a : Wall) :
    pairStabilizes C J ρ
      (standardWall C (standardLongest C (allBaseChoices C)) J a.val) := by
  obtain ⟨hi, hp, hd⟩ := a.property.2.2
  exact hp

theorem eligible_unequal (a : Wall) :
    unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi)
      b J a.val (eligible_insert C hstruct hroot hlevi J hJ ρ a) ρ := by
  obtain ⟨hi, hp, hd⟩ := a.property.2.2
  exact hd

local notation "Valid" => fun (a : Wall) (t : ND (Subtype.val a)) =>
  CarterOriginalStandardWallDataR17.Valid C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
    (Subtype.val a) (eligible_insert C hstruct hroot hlevi J hJ ρ a)
    (eligible_pair C hstruct hroot hlevi J ρ a) t

structure FamilyData where
  data : (a : Wall) → ND a.val
  valid : ∀ a, Valid a (data a)

include hproduct htwo hunramified hequal hcusp in
theorem exists_family_data :
    Nonempty (FamilyData C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB) := by
  have hall : ∀ a : Wall, ∃ t : ND a.val, Valid a t := by
    intro a
    exact CarterOriginalStandardWallDataR17.exists_valid
      C hstruct hroot hlevi hproduct htwo hunramified hequal
      F J hJ u hu ρ hirr hcusp Ξ hext hB
      a.val a.property.1 a.property.2.1
      (eligible_insert C hstruct hroot hlevi J hJ ρ a)
      (eligible_pair C hstruct hroot hlevi J ρ a)
      (eligible_unequal C hstruct hroot hlevi J hJ ρ a)
  choose data hdata using hall
  exact ⟨{ data := data, valid := hdata }⟩

end Feit.CarterStandardNormalizationFamilyR17
