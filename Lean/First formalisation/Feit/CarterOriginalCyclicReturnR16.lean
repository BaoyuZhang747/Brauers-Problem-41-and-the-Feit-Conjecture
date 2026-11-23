import Feit.CarterOriginalCyclicExtensionR16
import Feit.CarterOriginalCorrectedReturnR16

/-! The original induced cyclic extension and the SAME coefficient return.
The actual D unit is constructed from the proved period. Fixed original Levi
traces construct the source and induced semilinear maps and the quotient line;
the literal eta-inverse transport gives the return of this same extension.
Only complex field automorphisms are considered here. -/
noncomputable section
namespace Feit.CarterOriginalCyclicReturnR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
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

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ ρ
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) J u hu

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J ρ))
  (γ : ℂ ≃+* ℂ) (hfix : ∀ l : C.levi J, γ (ρ.character l) = ρ.character l)

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive hfix in
theorem exists_extension_return (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
    ∃ ν : carrier F.phi (C.levi J) (C.representative u) ⧸
        (lower F.phi (C.levi J)).subgroupOf
          (carrier F.phi (C.levi J) (C.representative u)) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom γ] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom γ] CP,
      ∃ E : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) CP,
        (∀ h x, A (Ξ h x) = (ν (QuotientGroup.mk'
          ((lower F.phi (C.levi J)).subgroupOf
            (carrier F.phi (C.levi J) (C.representative u))) h) : ℂ) • Ξ h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise γ A f.val) ∧
        (∀ g, E (SemidirectProduct.inl g) = induced C (hg) J hJ ρ g) ∧
        E (CyclicAutomorphismRepresentationR14.generatorElement F.phi) =
          CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
            (hroot hstruct) (hg) F J hJ u hu ρ Ξ hext z ∧
        ∀ a f, AC (E a f) =
          (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
            r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
            E a (AC f) := by
  letI := lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
  obtain ⟨ν, A, AC, hXi, hval, hnormal, hD⟩ :=
    CarterOriginalCorrectedReturnR16.exists_return C hstruct.2.2.2.2.1
      (hroot hstruct) (hg) F J hJ u hu ρ hirr Ξ hext γ hfix r horder hweyl
  obtain ⟨U, hU, hp, hc⟩ := CarterOriginalCyclicExtensionR16.exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu ρ hirr hcusp Ξ hext hpositive r horder hweyl z hz
  have hp' : U ^ orderOf F.phi = 1 := by rw [horder]; exact hp
  let E := CyclicAutomorphismRepresentationR14.representation F.phi
    (induced C (hg) J hJ ρ) U hc hp'
  refine ⟨ν, A, AC, E, hXi, hval, ?_, ?_, ?_⟩
  · intro g
    exact CyclicAutomorphismRepresentationR14.representation_inl F.phi
      (induced C (hg) J hJ ρ) U hc hp' g
  · exact (CyclicAutomorphismRepresentationR14.representation_generator F.phi
      (induced C (hg) J hJ ρ) U hc hp').trans hU
  · intro a f
    apply CyclicAutomorphismRepresentationR14.representation_semilinear_return
      F.phi (induced C (hg) J hJ ρ) U hc hp' γ AC
      (transportedLine F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
        r horder (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) ν)
      hnormal _ a f
    intro x
    rw [hU]
    exact hD z x

end Feit.CarterOriginalCyclicReturnR16
