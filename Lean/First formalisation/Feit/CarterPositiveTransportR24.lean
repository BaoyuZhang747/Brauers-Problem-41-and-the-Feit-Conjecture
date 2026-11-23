import Feit.CarterPositiveTransportResponseR24
import Feit.CarterPositiveTransportComponentR24

/-! Original hc:positive-transport endpoint. One normalization and one original
Hecke/transport family are constructed before all coefficient responses and
simple components. The selected component parent is still forthcoming WORK;
this file is uninstalled and untried until all actual parents and sole review.
No placeholder proof, admitted theorem or new manuscript premise is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveTransportR24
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

/-- All responses concern the already fixed original family and extension. -/
def CoefficientResponses (hweyl : u ^ r = 1) : Prop :=
  ∀ gamma : ℂ ≃+* ℂ,
    (∀ l : C.levi J, gamma (rho.character l) = rho.character l) →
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
              J rho W.T W.hTall W.hlin) (fun i => (W.parameter i : ℂ)) i) (AC f)

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive hwhole in
/-- The original square-field hypotheses construct the transport before every
response/component choice. The local component conclusion retains the SAME
source extension and quotient twist, without a fixed primitive assumption. -/
theorem exists_positive_transport (hweyl : u ^ r = 1)
    (hsquare : IsSquare (Fintype.card k)) :
    ∃ z : ℚ, 0 < z ∧ z ^ 2 = (Fintype.card k : ℚ) ∧
      ∃ W : TransportFamily C hstruct hroot hlevi F J hJ u hu rho Xi hext z r,
        (∀ g : G, W.Q.val * R g * W.Q.inv = R (F.phi g)) ∧
        (∀ g : G, inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext
          r horder z W (SemidirectProduct.inl g) = R g) ∧
        inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext r horder z W
          (CyclicAutomorphismRepresentationR14.generatorElement F.phi) = W.Q.val ∧
        CoefficientResponses C hstruct hroot hlevi F J hJ u hu rho Xi hext
          r horder z W hweyl ∧
        CarterPositiveTransportComponentR24.ComponentProperty
          C hstruct hroot hlevi F J hJ u hu rho Xi hext r horder z W hweyl := by
  obtain ⟨m, hm⟩ := hsquare
  have hm0 : m ≠ 0 := by
    intro hzero
    have hcard : Fintype.card k = 0 := by simpa [hzero] using hm
    exact (Fintype.card_ne_zero (α := k)) hcard
  have hz : (m : ℚ) ^ 2 = (Fintype.card k : ℚ) := by
    rw [hm, Nat.cast_mul, pow_two]
  obtain ⟨W⟩ := exists_transport_family
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive hwhole r horder hweyl m hz
  refine ⟨(m : ℚ), ?_, hz, W, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero hm0
  · exact CarterOriginalFixedCyclicReturnR24.covariance
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext
      m W.Q W.Q_value
  · exact inducedExtension_inl C hstruct hroot hlevi F J hJ u hu rho Xi hext
      r horder m W
  · exact inducedExtension_generator C hstruct hroot hlevi F J hJ u hu rho Xi hext
      r horder m W
  · intro gamma hfix
    exact CarterPositiveTransportResponseR24.exists_coefficient_response
      C hstruct hroot hlevi hproduct F J hJ u hu rho hirr Xi hext
      r horder m W hweyl gamma hfix
  · exact CarterPositiveTransportComponentR24.component_property
      C hstruct hroot hlevi hproduct F J hJ u hu rho hirr Xi hext
      r horder m W hweyl

end Feit.CarterPositiveTransportR24
