import Feit.CarterOriginalExtremeSourceFixedR18
import Feit.SimultaneousCoefficientReturnDataR18
import Feit.SimultaneousCoefficientReturnBuilderR18

/-! Assemble an already chosen original extreme-ray family and the SAME
already chosen extension. Every allowed automorphism receives one response
from that extension, and its actual source law fixes the entire family. -/
noncomputable section
open scoped Classical
namespace Feit.CarterExtremeFamilyReturnBuilderR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CyclicLiftFiniteCyclotomicModelR16
open CyclicLiftQuotientR14 (carrier lowerNormal)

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
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J ρ
local notation "Family" => CarterOriginalExtremeFamilyR18.FamilyData
  C hstruct hroot hlevi F J hJ u ρ hirr Ξ hext hB

variable [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
  (carrier F.phi (C.levi J) (C.representative u))).Normal]

def build_return (family : Family)
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (ext : CarterFiniteModelReturnWitnessR17.ExtensionWitness
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl) :
  SimultaneousCoefficientReturnDataR18.Data
    Family
    (CarterFiniteModelReturnWitnessR17.ExtensionWitness
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB r horder hweyl)
    (fun γ : K ≃+* K =>
      ∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x)
    (fun ext γ => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
      r horder hweyl ext.E γ)
    (fun family _ _ R => ∀ (q : Ray) (f : CP),
      R.AC ((family.data q).2.2.2 f) = (family.data q).2.2.2 (R.AC f)) := by
  exact SimultaneousCoefficientReturnBuilderR18.ofResponses
    family ext ext.response (fun γ R =>
      CarterOriginalExtremeSourceFixedR18.response_fixed
        C hstruct hroot hlevi F J hJ u hu ρ hirr Ξ hext hB
        family r horder hweyl ext.E γ R)

end Feit.CarterExtremeFamilyReturnBuilderR18
