import Feit.CommutantIsotypicExtensionR25
import Feit.CarterOriginalCommutantInterfaceR25
import Feit.CarterOriginalFieldResponseR25

/-! Every original constituent is extended using the prescribed literal field
operator. The canonical component and extension precede every response.
A separate common-response theorem chooses one source line and two maps before
applying them to all prescribed finite-coordinate constituent data. The original
whole-reflection hypothesis remains explicit; no square or Hecke model is chosen. -/
noncomputable section
namespace Feit.CarterOriginalIsotypicExtensionR25
open Representation PrimitiveIdempotentR2
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

local instance responseInvPair (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance responseInvPairSymm (sigma : ℂ ≃+* ℂ) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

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
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => CarterOffGammaRawReverseR15.standardGeometry C (hg)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "CP" => CarterOriginalCommutantInterfaceR25.carrier C (geo) J hJ rho
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
local notation "Eambient" => CarterOriginalFieldOperatorR25.extension C (geo) F J hJ rho Xi hext
local notation "H" => CarterOriginalCommutantInterfaceR25.algebraCarrier C (geo) J hJ rho
local notation "Phi" => CarterOriginalCommutantInterfaceR25.realization C (geo) J hJ rho

variable (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
  w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (CarterConstructedLongestFactsR15.allBaseChoices C) J rho)

local notation "hcomm" => CarterOriginalCommutantInterfaceR25.field_commute C hstruct hroot hlevi hproduct
  htwo hunramified hequal hG1 hG2 F J hJ rho hirr hcusp Xi hext hwhole
local notation "hcov" => CarterOriginalFieldOperatorR25.field_conjugation
  C (geo) F J hJ rho Xi hext
local notation "hpow" => CarterOriginalFieldOperatorR25.field_period
  C (geo) F J hJ rho Xi hext
local notation "Named" => HeckeCommutantIsotypicTransportR25.namedExtension
  R (Phi) Q (hcomm) F.phi (hcov) (hpow)
local notation "Comp" => HeckeCommutantIsotypicTransportR25.componentExtension
  R (Phi) Q (hcomm) F.phi (hcov) (hpow)

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  (tau : Representation ℂ G U) [IsIrreducible tau]

/-- The primitive, named extension and exact multiplicity precede every
prescribed coefficient response, on the SAME original induced carrier. -/
theorem exists_constituent_extension
    (hocc : Feit.characterInnerProduct (R).character tau.character ≠ 0) :
    ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧ (Phi) e = IsotypicCharacterProjectorR2.intertwiner tau R ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
        ∃ t : Representation.Equiv tau ((Phi) pi.val).range.toRepresentation,
          let E := (CyclicNormalEquivalenceTransportR24.extension F.phi
                    ((Phi) pi.val).range.toRepresentation tau t
                    (HeckeCommutantIsotypicTransportR25.primitiveExtension
                      R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he pi))
          IsIrreducible E ∧
          (∀ g, E (SemidirectProduct.inl g) = tau g) ∧
          (∀ x, (t (E (generatorElement F.phi) x) : CP) = (Units.val Q) (t x : CP)) ∧
          (∀ a, Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
            ((Comp) e he) a = Feit.characterInnerProduct (R).character tau.character *
              Representation.character (k := ℂ) (V := U) E a) ∧
          ∀ (gamma : ℂ ≃+* ℂ) (S : CP ≃ₛₗ[gamma.toRingHom] CP),
            (∀ g x, S (R g x) = R g (S x)) →
            ∀ nu : Ambient F.phi ⧸ normal F.phi →* ℂˣ,
              (∀ x, S ((Units.val Q) x) =
                (nu (generator F.phi) : ℂ) • (Units.val Q) (S x)) →
              (∀ g, gamma (tau.character g) = tau.character g) →
              ∃ T : U ≃ₛₗ[gamma.toRingHom] U,
                (∀ a x, T (E a x) =
                  (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) • E a (T x)) ∧
                ∀ a, gamma (Representation.character (k := ℂ) (V := U) E a) =
                  (nu (QuotientGroup.mk' (normal F.phi) a) : ℂ) *
                    Representation.character (k := ℂ) (V := U) E a := by
  letI : FiniteDimensional ℂ CP := inferInstance
  exact CommutantIsotypicExtensionR25.exists_constituent_extension
    R Q (hcomm) F.phi (hcov) (hpow) tau hocc

/-- One original response serves every prescribed finite-coordinate constituent.
All constituent data are universal here, so none is selected after gamma. -/
theorem exists_common_response (gamma : ℂ ≃+* ℂ)
    (hfix : ∀ l : C.levi J, gamma (rho.character l) = rho.character l) :
    letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    ∃ nu : carrier F.phi (C.levi J) 1 ⧸
        (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1) →* ℂˣ,
      ∃ A : (Fin d → ℂ) ≃ₛₗ[gamma.toRingHom] (Fin d → ℂ),
      ∃ AC : CP ≃ₛₗ[gamma.toRingHom] CP,
        (∀ h x, A (Xi h x) = (nu (QuotientGroup.mk'
          ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
            Xi h (A x)) ∧
        (∀ f : CP, ∀ x : G, (AC f).val x = A (f.val x)) ∧
        (∀ g f, AC (R g f) = R g (AC f)) ∧
        (∀ f : CP, AC ((Units.val Q) f) =
          (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
            (orderOf F.phi) rfl (map_one F.phi)
            (by simpa only [one_pow] using (C.levi J).one_mem) nu
              (generator F.phi) : ℂ) • (Units.val Q) (AC f)) ∧
        (∀ a f, AC (Eambient a f) =
          (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
            (orderOf F.phi) rfl (map_one F.phi)
            (by simpa only [one_pow] using (C.levi J).one_mem) nu
              (QuotientGroup.mk' (normal F.phi) a) : ℂ) • Eambient a (AC f)) ∧
        ∀ (n : ℕ) (tau : Representation ℂ G (Fin n → ℂ)), IsIrreducible tau →
          ∀ (e : H) (he : IsIdempotentElem e), IsSimpleRing he.Corner →
            ∀ pi : he.Corner, IsPrimitive pi →
              ∀ t : Representation.Equiv tau ((Phi) pi.val).range.toRepresentation,
                (∀ g, gamma (tau.character g) = tau.character g) →
                ∃ T : (Fin n → ℂ) ≃ₛₗ[gamma.toRingHom] (Fin n → ℂ),
                  (∀ a x, T ((CyclicNormalEquivalenceTransportR24.extension F.phi
                    ((Phi) pi.val).range.toRepresentation tau t
                    (HeckeCommutantIsotypicTransportR25.primitiveExtension
                      R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he pi)) a x) =
                    (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
                      (orderOf F.phi) rfl (map_one F.phi)
                      (by simpa only [one_pow] using (C.levi J).one_mem) nu
                        (QuotientGroup.mk' (normal F.phi) a) : ℂ) •
                          (CyclicNormalEquivalenceTransportR24.extension F.phi
                    ((Phi) pi.val).range.toRepresentation tau t
                    (HeckeCommutantIsotypicTransportR25.primitiveExtension
                      R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he pi)) a (T x)) ∧
                  ∀ a, gamma (Representation.character (k := ℂ) (V := Fin n → ℂ)
                    ((CyclicNormalEquivalenceTransportR24.extension F.phi
                    ((Phi) pi.val).range.toRepresentation tau t
                    (HeckeCommutantIsotypicTransportR25.primitiveExtension
                      R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he pi))) a) =
                    (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
                      (orderOf F.phi) rfl (map_one F.phi)
                      (by simpa only [one_pow] using (C.levi J).one_mem) nu
                        (QuotientGroup.mk' (normal F.phi) a) : ℂ) *
                          Representation.character (k := ℂ) (V := Fin n → ℂ)
                            ((CyclicNormalEquivalenceTransportR24.extension F.phi
                    ((Phi) pi.val).range.toRepresentation tau t
                    (HeckeCommutantIsotypicTransportR25.primitiveExtension
                      R (Phi) Q (hcomm) F.phi (hcov) (hpow) e he pi))) a := by
  letI : FiniteDimensional ℂ CP := inferInstance
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  obtain ⟨nu, A, AC, hXi, hvalue, hnormal, hQ, hE⟩ :=
    CarterOriginalFieldResponseR25.exists_return
      C (geo) F J hJ rho hirr Xi hext gamma hfix
  refine ⟨nu, A, AC, hXi, hvalue, hnormal, hQ, hE, ?_⟩
  intro n tau hirrtau e he hs pi hpi t hfixtau
  letI : IsIrreducible tau := hirrtau
  letI : IsSimpleRing he.Corner := hs
  exact HeckeCommutantIsotypicTransportR25.exists_named_return R (Phi) Q (hcomm)
    F.phi (hcov) (hpow) tau e he pi hpi t gamma AC hnormal
    (transportedLine F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
      (orderOf F.phi) rfl (map_one F.phi)
      (by simpa only [one_pow] using (C.levi J).one_mem) nu) hQ hfixtau

end Feit.CarterOriginalIsotypicExtensionR25
