import Feit.CarterFiniteModelExtensionR16
import Feit.CarterFiniteModelExtensionReturnR16

/-! Choose the original finite-model induced extension before any coefficient
automorphism. The SAME original character-field condition then constructs its
semilinear return and literal eta-inverse quotient character. No new model,
extension, generator-return premise or automorphism of the complex field is used. -/
noncomputable section
namespace Feit.CarterFiniteModelCyclicReturnR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CyclicLiftFiniteCyclotomicModelR16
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
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive in
theorem exists_extension_return (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ z : ℚ, 0 < z ∧ z ^ 2 = (Fintype.card k : ℚ) ∧
      ∃ E : Representation K (CyclicAutomorphismAmbient.Ambient F.phi) CP,
        (∀ g, E (SemidirectProduct.inl g) =
          CarterOriginalCoefficientActionR16.induced C (hg) J hJ (ρK) g) ∧
        E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
          CarterOriginalCoefficientPeriodR16.corrected C (hg) J hJ (ρK)
            (hBN) (hroot hstruct) F u hu (ΞK) (hK) z ∧
        ∀ γ : K ≃+* K,
          (∀ x : K, (x : ℂ) ∈ characterField ρ.character → γ x = x) →
          ∃ ν : carrier F.phi (C.levi J) (C.representative u) ⧸
              (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
                (carrier F.phi (C.levi J) (C.representative u)) →* Kˣ,
            ∃ A : (Fin d → K) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → K),
            ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
              (∀ h x, A (ΞK h x) = (ν (QuotientGroup.mk'
                ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
                  (carrier F.phi (C.levi J) (C.representative u))) h) : K) • ΞK h (A x)) ∧
              (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise (H := G) γ A f.val) ∧
              ∀ a f, AC (E a f) =
                (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
                  r horder (F.fixes_representatives u)
                  (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
                    (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : K) •
                  E a (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  have hmodel := CarterFiniteModelExtensionR16.exists_extension
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hB hpositive r horder hweyl hsquare
  obtain ⟨z, hzpos, hz, E, hE, hgen⟩ := hmodel
  refine ⟨z, hzpos, hz, E, hE, hgen, ?_⟩
  intro γ hfield
  exact CarterFiniteModelExtensionReturnR16.return_of_generator
    C (hBN) (hroot hstruct) (hg) F J hJ u hu ρ hirr Ξ hext hB
    z E hE hgen γ hfield r horder hweyl

end Feit.CarterFiniteModelCyclicReturnR16
