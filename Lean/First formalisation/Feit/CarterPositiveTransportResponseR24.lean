import Feit.CarterPositiveTransportFamilyR24
import Feit.CarterOriginalSupportedCoefficientFixedR24

/-! The fixed original family and induced extension retain the SAME source
coefficient response on every normalized generator. No component is selected. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveTransportResponseR24
open CarterPositiveTransportFamilyR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17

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
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "R" => CarterOriginalCorrectedActionR16.induced C (hg) J hJ rho

variable (r : ℕ) (horder : orderOf F.phi = r) (z : ℚ)
  (W : TransportFamily C hstruct hroot hlevi F J hJ u hu rho Xi hext z r)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) J u hu
local notation "E" => inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext
  r horder z W

include hproduct hirr in
/-- The SAME source response fixes the SAME normalized generators. The induced
extension and full Hecke realization have already been chosen before gamma. -/
theorem exists_coefficient_response (hweyl : u ^ r = 1)
    (gamma : ℂ ≃+* ℂ) (hfix : ∀ l : C.levi J, gamma (rho.character l) = rho.character l) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    ∃ nu : CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) ⧸
        (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
          (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
            (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))) h) : ℂ) •
              Xi h (A x)) ∧
        (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma A f.val) ∧
        (∀ g f, AC (R g f) = R g (AC f)) ∧
        (∀ f : CP, AC (W.Q.val f) =
          (CyclicLiftQuotientR14.transportedLine F.phi (C.levi J) (C.representative u)
            (F.levi_map J) (hn) r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
              (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • W.Q.val (AC f)) ∧
        (∀ a f, AC (E a f) =
          (CyclicLiftQuotientR14.transportedLine F.phi (C.levi J) (C.representative u)
            (F.levi_map J) (hn) r horder (F.fixes_representatives u)
            (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
              (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
                E a (AC f)) ∧
        ∀ i f, AC (W.Phi (CoxeterHeckePresentationR2.generator ℂ
            (matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
              J rho W.T W.hTall W.hlin) (fun i => (W.parameter i : ℂ)) i) f) =
          W.Phi (CoxeterHeckePresentationR2.generator ℂ
            (matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
              J rho W.T W.hTall W.hlin) (fun i => (W.parameter i : ℂ)) i) (AC f) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  obtain ⟨nu, A, AC, hXi, hval, hnormal, hQret, hEret⟩ :=
    CarterOriginalFixedCyclicReturnR24.exists_return
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext
      r horder hweyl z W.Q W.Q_value W.Q_period hirr gamma hfix
  refine ⟨nu, A, AC, hXi, hval, hnormal, hQret, hEret, ?_⟩
  intro i f
  rw [W.Phi_generator]
  letI : Representation.IsIrreducible rho := hirr
  have hA : ∀ l x, A (rho l x) = rho l (A x) := by
    intro l x
    exact CyclicLiftCarrierCoefficientReturnR14.lower_commutes
      F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn)
      Xi rho hext nu gamma A hXi l x
  exact CarterOriginalSupportedCoefficientFixedR24.ray_supported_fixed
    C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct) (hg) pin J hJ rho
    (allBaseChoices C) (i : X ⧸ C.rootSpan J) (W.hTall i i.property)
    (W.A i) (W.supported i) (W.nonzero i) (W.parameter i)
    (W.positive_parameter i) (W.quadratic i) gamma A hA AC hval f

end Feit.CarterPositiveTransportResponseR24
