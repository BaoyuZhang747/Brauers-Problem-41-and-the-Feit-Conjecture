import Feit.CarterFiniteModelExtremeDataR18
import Feit.CarterOriginalCoefficientPeriodR16

/-! A simultaneous family of normalizations for ALL original positive extreme
Gamma rays, on the ONE lower model of the chosen Xi. Original closed signatures
construct the geometry, and the original square cardinality supplies the scale. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalExtremeFamilyR18
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CyclicLiftFiniteCyclotomicModelR16
open CyclicLiftQuotientR14 (carrier)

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
  (u : D.W) {d : ℕ}
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible ρ) (hcusp : Cuspidal C J ρ)
  (Ξ : Representation ℂ (carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)
  (hB : BrauerRealisationInput (carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))

def EligibleRay :=
  {q : X ⧸ C.rootSpan J //
    q ∈ relativeGamma C (hg) (allBaseChoices C) J ρ ∧
    PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J ρ) q}

local notation "Ray" => EligibleRay C hstruct hroot hlevi J ρ
local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C J F.phi (C.representative u) ρ Ξ hext hirr hB (hg) hJ
local notation "Valid" => fun (q : Ray) (t : ND) =>
  CarterFiniteModelExtremeDataR18.Valid
    C J F.phi (C.representative u) ρ Ξ hext hirr hB
    (hBN) (hroot hstruct) (hg) (allBaseChoices C) hJ
    (Subtype.val q) (And.left (Subtype.property q)) t

structure FamilyData where
  data : Ray → ND
  valid : ∀ q, Valid q (data q)

include hproduct htwo hunramified hequal hG1 hG2 hcusp in
theorem exists_family_data (hsquare : IsSquare (Fintype.card k)) :
    Nonempty (FamilyData C hstruct hroot hlevi F J hJ u ρ hirr Ξ hext hB) := by
  obtain ⟨m, hm⟩ := hsquare
  have hz : (m : ℚ) ^ 2 = (Fintype.card k : ℚ) := by
    rw [hm, Nat.cast_mul, pow_two]
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  have hall : ∀ q : Ray, ∃ t : ND, Valid q t := by
    intro q
    exact CarterFiniteModelExtremeDataR18.exists_valid
      C J F.phi (C.representative u) ρ Ξ hext hirr hB
      (hBN) (hroot hstruct) (hg) (allBaseChoices C) hJ q.val q.property.1
      (hproduct hstruct) hstruct.2.2.2.2.2.2 (hG1 hstruct) (hG2 hstruct) pin
      htwo' hunramified' hequal' hcusp q.property.2 m hz
  choose data hdata using hall
  exact ⟨{
    data := data
    valid := hdata }⟩

end Feit.CarterOriginalExtremeFamilyR18
