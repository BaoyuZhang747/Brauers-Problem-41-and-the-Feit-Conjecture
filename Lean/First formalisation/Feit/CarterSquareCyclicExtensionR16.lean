import Feit.CarterOriginalCyclicExtensionR16

/-! A square field cardinality supplies a positive rational normalization.
The original induced extension is then constructed with that normalization;
no rational square-root witness is an input. All other original source and
Carter signatures are unchanged. -/
noncomputable section
namespace Feit.CarterSquareCyclicExtensionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16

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
theorem exists_extension (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    ∃ z : ℚ, 0 < z ∧ z ^ 2 = (Fintype.card k : ℚ) ∧
      ∃ E : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi)
          (standardInducedSpace C (standardGeometry C (hg)) J hJ ρ),
        (∀ g, E (SemidirectProduct.inl g) = induced C (hg) J hJ ρ g) ∧
        E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
          CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
            (hroot hstruct) (hg) F J hJ u hu ρ Ξ hext z := by
  obtain ⟨m, hm⟩ := hsquare
  have hm0 : m ≠ 0 := by
    intro hzero
    have hcard : Fintype.card k = 0 := by simpa [hzero] using hm
    exact (Fintype.card_ne_zero (α := k)) hcard
  have hz : (m : ℚ) ^ 2 = (Fintype.card k : ℚ) := by
    rw [hm, Nat.cast_mul, pow_two]
  refine ⟨(m : ℚ), ?_, hz, ?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero hm0
  · exact CarterOriginalCyclicExtensionR16.exists_extension
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu ρ hirr hcusp Ξ hext hpositive r horder hweyl m hz

end Feit.CarterSquareCyclicExtensionR16
