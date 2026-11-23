import Feit.CarterPositiveTransportResponseR24
import Feit.HeckeCoefficientFieldPeriodR24
import Feit.HeckeOriginalPrimitiveMovingReturnR24
import Feit.HeckeCornerPrimitiveExistenceR24
import Feit.HeckeOriginalPrimitiveNormalR24

/-! The original family supplies the prescribed constituent extension before
coefficient responses. The component identity is defined over the same field
because B has positive finite period. The primitive may move under a response;
the existing equivalent-copy return acts on the same original primitive range.
No new realization, fixed-primitive premise or rationality of B is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveTransportComponentR24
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

open Representation PrimitiveIdempotentR2

/-- Store the original rational parameter as a literal element of the subfield.
Its image in complex numbers is definitionally the original parameter. -/
def coefficientParameters {ι : Type*} (param : ι → ℚ)
    (L : IntermediateField ℚ ℂ) : ι → L := fun i =>
  ⟨(param i : ℂ), by
    rw [← eq_ratCast (algebraMap ℚ ℂ) (param i)]
    exact L.algebraMap_mem (param i)⟩

local notation "M" => matrix C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (hg)
  (allBaseChoices C) J rho W.T W.hTall W.hlin
local notation "H" => CoxeterHeckePresentationR2.Algebra ℂ (M)
  (fun i => (W.parameter i : ℂ))
local notation "delta" => HeckeDiagramAutomorphismR18.automorphism ℂ (M)
  (fun i => (W.parameter i : ℂ)) W.tau W.matrix_preserved
  (fun i => congrArg (fun a : ℚ => (a : ℂ)) (W.parameter_preserved i))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) J u hu
local notation "hv" => CarterOriginalFixedCyclicReturnR24.covariance
  C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (hg) F J hJ u hu rho Xi hext z W.Q W.Q_value

/-- This is the existing literal original-range construction with the SAME Q/B. -/
def componentExtension (e : H) (he : IsIdempotentElem e) (B : he.Cornerˣ)
    (hinner : ∀ a : he.Corner, (delta) a.val = (B.val * a * B.inv).val)
    (hBr : B ^ r = 1) (pi : he.Corner) :
    Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi)
      (LinearMap.range (W.Phi pi.val).toLinearMap) :=
  HeckeOriginalPrimitiveExtensionR18.extension R W.Phi e he W.Q (delta)
    (fun a => W.Phi_action a) B hinner F.phi (hv)
    (by rw [horder]; exact W.Q_period) (by rw [horder]; exact hBr) pi

local notation "Ext" => componentExtension C hstruct hroot hlevi F J hJ u hu rho
  Xi hext r horder z W

/-- One primitive and its prescribed extension precede every coefficient response.
The only field-of-definition premise is the manuscript premise on the SAME B. -/
def ComponentProperty (hweyl : u ^ r = 1) : Prop :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  ∀ (L : IntermediateField ℚ ℂ) (e : H) (he : IsIdempotentElem e)
    (_hsimple : IsSimpleRing he.Corner) (B : he.Cornerˣ)
    (hinner : ∀ a : he.Corner, (delta) a.val = (B.val * a * B.inv).val)
    (hBr : B ^ r = 1),
    B.val.val ∈ Set.range (HeckeScalarExtensionR18.coefficientMap L ℂ (M)
      (coefficientParameters W.parameter L)) →
    ∃ pi : he.Corner, IsPrimitive pi ∧
      Representation.IsIrreducible (k := ℂ) (G := G)
        (V := (Representation.IntertwiningMap.range (R) (R) (W.Phi pi.val)).toSubmodule)
        (W.Phi pi.val).range.toRepresentation ∧
      Representation.IsIrreducible (k := ℂ)
        (G := CyclicAutomorphismAmbient.Ambient F.phi)
        (V := LinearMap.range (W.Phi pi.val).toLinearMap)
        ((Ext) e he B hinner hBr pi) ∧
      (∀ g, (Ext) e he B hinner hBr pi (SemidirectProduct.inl g) =
        (W.Phi pi.val).range.toRepresentation g) ∧
      (∀ x, ((Ext) e he B hinner hBr pi
          (CyclicAutomorphismRepresentationR14.generatorElement F.phi) x : CP) =
        W.Q.val (W.Phi B.inv.val (x : CP))) ∧
      (∀ pi' : he.Corner, IsPrimitive pi' →
        ∃ c : he.Corner, pi' * c * pi ≠ 0 ∧
          ∃ t : Representation.Equiv ((Ext) e he B hinner hBr pi)
              ((Ext) e he B hinner hBr pi'),
            ∀ x, (t x : CP) = W.Phi pi'.val (W.Phi c.val (x : CP))) ∧
      ∀ (gamma : ℂ ≃+* ℂ),
        (∀ l : C.levi J, gamma (rho.character l) = rho.character l) →
        (∀ c : L, gamma (c : ℂ) = (c : ℂ)) →
        ∃ nu : CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u) ⧸
            (CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
              (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) →* ℂˣ,
          ∃ A : (Fin d → ℂ) ≃ₛₗ[RingHomClass.toRingHom gamma] (Fin d → ℂ),
            (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
              ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
                (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))) h) : ℂ) •
                  Xi h (A x)) ∧
            ∃ AC : CP ≃ₛₗ[RingHomClass.toRingHom gamma] CP,
              (∀ f : CP, (AC f).val = CoinducedSemilinearReturnR13.pointwise gamma A f.val) ∧
              (∀ a f, AC (inducedExtension C hstruct hroot hlevi F J hJ u hu
                  rho Xi hext r horder z W a f) =
                (CyclicLiftQuotientR14.transportedLine F.phi (C.levi J) (C.representative u)
                  (F.levi_map J) (hn) r horder (F.fixes_representatives u)
                  (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
                    (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
                  inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext
                    r horder z W a (AC f)) ∧
            ∃ S : LinearMap.range (W.Phi pi.val).toLinearMap
                ≃ₛₗ[RingHomClass.toRingHom gamma] LinearMap.range (W.Phi pi.val).toLinearMap,
              ∀ a x, S ((Ext) e he B hinner hBr pi a x) =
                (CyclicLiftQuotientR14.transportedLine F.phi (C.levi J) (C.representative u)
                  (F.levi_map J) (hn) r horder (F.fixes_representatives u)
                  (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
                    (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal F.phi) a) : ℂ) •
                      (Ext) e he B hinner hBr pi a (S x)

include hproduct hirr in
/-- All component/primitive data are fixed before gamma; no hP is assumed. -/
theorem component_property (hweyl : u ^ r = 1) :
    ComponentProperty C hstruct hroot hlevi F J hJ u hu rho Xi hext r horder z W hweyl := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  intro L e he hsimple B hinner hBr hBL
  letI : IsSimpleRing he.Corner := hsimple
  letI : FiniteDimensional ℂ CP := inferInstance
  obtain ⟨pi, hpi⟩ := HeckeCornerPrimitiveExistenceR24.exists_corner_primitive
    (K := ℂ) R W.Phi e he
  have hQr : W.Q ^ orderOf F.phi = 1 := by rw [horder]; exact W.Q_period
  have hBr' : B ^ orderOf F.phi = 1 := by rw [horder]; exact hBr
  refine ⟨pi, hpi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact HeckeOriginalPrimitiveNormalR24.range_irreducible
      (G := G) (V := CP) («H» := (H)) R W.Phi e he pi hpi
  · exact HeckeOriginalPrimitiveExtensionR18.extension_irreducible
      R W.Phi e he W.Q (delta) (fun a => W.Phi_action a) B hinner
      F.phi (hv) hQr hBr' pi hpi
  · exact HeckeOriginalPrimitiveExtensionR18.extension_inl
      R W.Phi e he W.Q (delta) (fun a => W.Phi_action a) B hinner
      F.phi (hv) hQr hBr' pi
  · exact HeckeOriginalPrimitiveExtensionR18.extension_generator_apply
      R W.Phi e he W.Q (delta) (fun a => W.Phi_action a) B hinner
      F.phi (hv) hQr hBr' pi
  · intro pi' hpi'
    exact HeckeOriginalPrimitiveExtensionR18.exists_copy_equivalence
      R W.Phi e he W.Q (delta) (fun a => W.Phi_action a) B hinner
      F.phi (hv) hQr hBr' pi pi' hpi hpi'
  · intro gamma hfix hscalar
    obtain ⟨nu, A, AC, hXi, hval, hnormal, hQret, hEret, hgen⟩ :=
      CarterPositiveTransportResponseR24.exists_coefficient_response
        C hstruct hroot hlevi hproduct F J hJ u hu rho hirr Xi hext
        r horder z W hweyl gamma hfix
    have hr : r ≠ 0 := by
      rw [← horder]
      exact (orderOf_pos F.phi).ne'
    have heL : e ∈ Set.range (HeckeScalarExtensionR18.coefficientMap L ℂ (M)
        (coefficientParameters W.parameter L)) :=
      HeckeCoefficientFieldPeriodR24.identity_mem_range_of_period
        (HeckeScalarExtensionR18.coefficientMap L ℂ (M)
          (coefficientParameters W.parameter L)).toRingHom e he B r hr hBr hBL
    have hE : ∀ x, AC (W.Phi e x) = W.Phi e (AC x) :=
      HeckeCoefficientFieldCorrectionR24.definedOver_commutes
        (M) (coefficientParameters W.parameter L) R W.Phi gamma AC.toLinearMap
        hscalar hgen e heL
    have hB : ∀ x, AC (W.Phi B.val.val x) = W.Phi B.val.val (AC x) :=
      HeckeCoefficientFieldCorrectionR24.definedOver_commutes
        (M) (coefficientParameters W.parameter L) R W.Phi gamma AC.toLinearMap
        hscalar hgen B.val.val hBL
    let nu' : CyclicAutomorphismAmbient.Ambient F.phi ⧸
        CyclicAutomorphismAmbient.normal F.phi →* ℂˣ :=
      CyclicLiftQuotientR14.transportedLine
        F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn) r horder
        (F.fixes_representatives u)
        (CarterRepresentativeDefectR15.power_mem_levi C J u r hweyl) nu
    have hSQ : ∀ x : CP, AC (W.Q.val x) =
        (nu' (CyclicAutomorphismAmbient.generator F.phi) : ℂ) • W.Q.val (AC x) := hQret
    have hreturn := HeckeOriginalPrimitiveMovingReturnR24.exists_semilinear_return
      (G := G) (V := CP) («H» := (H)) (rho := R) (Phi := W.Phi)
      (e := e) (he := he) (Q := W.Q) («delta» := (delta))
      (hQ := fun a => W.Phi_action a) (B := B) (hinner := hinner)
      (psi := F.phi) (hcov := (hv)) (hQr := hQr) (hBr := hBr')
      (sigma := gamma) (p := pi) (hp := hpi) (S := AC) (hE := hE)
      (nu := nu') (hSrho := hnormal) (hSQ := hSQ) (hB := hB)
    obtain ⟨S, hS⟩ := hreturn
    exact ⟨nu, A, hXi, AC, hval, hEret, S, hS⟩

end Feit.CarterPositiveTransportComponentR24
