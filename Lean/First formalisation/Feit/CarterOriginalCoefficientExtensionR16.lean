import Feit.CarterOriginalCoefficientPeriodR16
import Feit.CarterOriginalCoefficientActionR16
import Feit.CyclicAutomorphismRepresentationR14

/-! The actual coefficient-field corrected operator is a unit because its proved finite
period is nonzero. Its covariance gives an extension of the original induced
representation to the literal field-automorphism semidirect product. The same
operator is retained. Selected constituents, Hecke permutation and coefficient
similarity are separate; no inverse or period is supplied as a hypothesis. -/
noncomputable section
namespace Feit.CarterOriginalCoefficientExtensionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCoefficientActionR16
open CarterOriginalCoefficientPeriodR16 (space)

variable {G I X Y K : Type*} [Group G] [Fintype G] [Fintype I]
  [Field K] [CharZero K] [Algebra K ℂ]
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
  (ρ : Representation K (C.levi J) (Fin d → K))
  (hirr : Representation.IsIrreducible (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (hcusp : Cuspidal C J (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (Ξ : Representation K
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → K))
  (hext : ∀ l : C.levi J,
    Ξ (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi J)
      (C.representative u) l) = ρ l)

local notation "hg" => original_geometry C hstruct hroot hlevi

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J
      (coordinateScalarExtension (algebraMap K ℂ) ρ))
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J
      (coordinateScalarExtension (algebraMap K ℂ) ρ)))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_corrected_unit (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ U : (Module.End K (space C (hg) J hJ ρ))ˣ,
      U.val = CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ ρ
        hstruct.2.2.2.2.1 (hroot hstruct) F u hu Ξ hext z ∧
      U ^ r = 1 ∧
      ∀ g, U.val * induced C (hg) J hJ ρ g * U.inv =
        induced C (hg) J hJ ρ (F.phi g) := by
  have hA := CarterOriginalCoefficientPeriodR16.corrected_period
    (C := C) (J := J) (hJ := hJ) (ρ := ρ) (F := F) (u := u) (hu := hu)
    (Ξ := Ξ) (hext := hext) (hstruct := hstruct) (hroot' := hroot)
    (hlevi := hlevi) (hproduct := hproduct) (htwo := htwo)
    (hunramified := hunramified) (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (hirr := hirr) (hcusp := hcusp) (hpositive := hpositive) r horder hweyl z hz
  have hr : r ≠ 0 := by
    rw [← horder]
    exact (orderOf_pos F.phi).ne'
  let U := Units.ofPowEqOne
    (CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ ρ
      hstruct.2.2.2.2.1 (hroot hstruct) F u hu Ξ hext z) r hA hr
  refine ⟨U, rfl, Units.pow_ofPowEqOne hA hr, ?_⟩
  intro g
  have hc := corrected_mul C (hg) J hJ ρ hstruct.2.2.2.2.1
    (hroot hstruct) F u hu Ξ hext z g
  change U.val * induced C (hg) J hJ ρ g * U.inv = _
  calc
    _ = (induced C (hg) J hJ ρ (F.phi g) * U.val) * U.inv :=
      congrArg (fun A => A * U.inv) hc
    _ = induced C (hg) J hJ ρ (F.phi g) := by
      rw [mul_assoc, U.val_inv, mul_one]

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_extension (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    ∃ E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi)
        (space C (hg) J hJ ρ),
      (∀ g, E (SemidirectProduct.inl g) = induced C (hg) J hJ ρ g) ∧
      E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
        CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ ρ
          hstruct.2.2.2.2.1 (hroot hstruct) F u hu Ξ hext z := by
  obtain ⟨U, hU, hp, hc⟩ := exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hpositive r horder hweyl z hz
  have hp' : U ^ orderOf F.phi = 1 := by rw [horder]; exact hp
  refine ⟨CyclicAutomorphismRepresentationR14.representation F.phi
    (induced C (hg) J hJ ρ) U hc hp', ?_, ?_⟩
  · intro g
    exact CyclicAutomorphismRepresentationR14.representation_inl F.phi
      (induced C (hg) J hJ ρ) U hc hp' g
  · exact (CyclicAutomorphismRepresentationR14.representation_generator F.phi
      (induced C (hg) J hJ ρ) U hc hp').trans hU

end Feit.CarterOriginalCoefficientExtensionR16
