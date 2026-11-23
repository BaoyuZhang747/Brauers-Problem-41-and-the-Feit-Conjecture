import Feit.CarterOriginalCorrectedPeriodR16
import Feit.CarterConstructedOriginalDataR16

/-! The original closed Carter signatures supply every auxiliary geometry
and longest choice in the corrected-period conclusion. The original Xi and
its restriction remain the SAME representation; no field-character equality,
normalized word, period, all-base geometry or chosen longest is an input. -/
noncomputable section
namespace Feit.CarterOriginalCorrectedConclusionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14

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
  (Ξ : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)

local notation "hg" => original_geometry C hstruct hroot hlevi

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem corrected_period (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu ρ Ξ hext z ^ r = 1 := by
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  exact CarterOriginalCorrectedPeriodR16.corrected_period C hstruct.2.2.2.2.1
    (hroot hstruct) (hg) F J hJ u hu ρ Ξ hext (allBaseChoices C)
    htwo' hunramified' hequal' (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) hirr hcusp hpositive r horder hweyl z hz

end Feit.CarterOriginalCorrectedConclusionR16
