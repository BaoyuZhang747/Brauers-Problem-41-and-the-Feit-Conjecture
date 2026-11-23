import Feit.CarterCyclotomicModelDataR16
import Feit.CarterOriginalCoefficientExtensionR16

/-! The SAME original complex Xi is realized once over its constructed finite
cyclotomic field. Its lower comparison supplies the original Carter hypotheses,
and a square field cardinality supplies a positive rational normalization.
The resulting extension acts on the actual induced space of that lower model.
The old Brauer input on the literal Xi carrier is separate from the eight
Carter signatures; no coefficient-field model or period is an extra premise. -/
noncomputable section
namespace Feit.CarterFiniteModelExtensionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CyclicLiftFiniteCyclotomicModelR16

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
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "K" => FiniteCyclotomicRealisation.field
  (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)
local notation "ρK" => lower F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
local notation "ΞK" => FiniteCyclotomicRealisation.representation
  (model F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB)
local notation "hK" => lower_restriction F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
theorem exists_extension (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    ∃ z : ℚ, 0 < z ∧ z ^ 2 = (Fintype.card k : ℚ) ∧
      ∃ E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi)
          (CarterOriginalCoefficientPeriodR16.space C (hg) J hJ ρK),
        (∀ g, E (SemidirectProduct.inl g) =
          CarterOriginalCoefficientActionR16.induced C (hg) J hJ ρK g) ∧
        E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
          CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ ρK
            hstruct.2.2.2.2.1 (hroot hstruct) F u hu ΞK hK z := by
  have hi : Representation.IsIrreducible
      (coordinateScalarExtension (algebraMap K ℂ) ρK) :=
    lower_absolutely_irreducible F.phi (C.levi J) (C.representative u) ρ Ξ hext hirr hB
  have hc : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρK) :=
    CarterCyclotomicModelDataR16.model_cuspidal
      C J F.phi (C.representative u) ρ Ξ hext hirr hB hcusp
  have hΓ := CarterCyclotomicModelDataR16.model_positiveRelativeGamma
    C J F.phi (C.representative u) ρ Ξ hext hirr hB (hg) (allBaseChoices C)
  have hp : Set.MapsTo (relativeEquiv C J u hu)
      (positiveRelativeGamma C (hg) (allBaseChoices C) J
        (coordinateScalarExtension (algebraMap K ℂ) ρK))
      (positiveRelativeGamma C (hg) (allBaseChoices C) J
        (coordinateScalarExtension (algebraMap K ℂ) ρK)) := by
    simpa only [← hΓ] using hpositive
  obtain ⟨m, hm⟩ := hsquare
  have hm0 : m ≠ 0 := by
    intro hzero
    have hcard : Fintype.card k = 0 := by simpa [hzero] using hm
    exact (Fintype.card_ne_zero (α := k)) hcard
  have hz : (m : ℚ) ^ 2 = (Fintype.card k : ℚ) := by
    rw [hm, Nat.cast_mul, pow_two]
  refine ⟨(m : ℚ), ?_, hz, ?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero hm0
  · exact CarterOriginalCoefficientExtensionR16.exists_extension
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu ρK hi hc ΞK hK hp r horder hweyl m hz

end Feit.CarterFiniteModelExtensionR16
