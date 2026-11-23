import Feit.CommutantIsotypicConclusionR26
import Feit.CarterOriginalCommutantInterfaceR25
import Feit.CarterOriginalFieldResponseR25
import Feit.CarterOriginalAmbientInductionR25
import Feit.CyclotomicComplexCharacterCompatibilityR25
import Feit.CyclicLiftFiniteCyclotomicModelR16

/-! Character packaging of the prescribed original field extensions.
Each occurring character retains its original component, primitive range and
chosen extension before all coefficient automorphisms.
One compatible complex automorphism and one response of the SAME Xi give both
Galois twists. The original whole-reflection input remains explicit. No induced
isotypic comparison or matched-pair conclusion is asserted here. -/
noncomputable section
namespace Feit.CarterOriginalCharacterExtensionR25
open Representation PrimitiveIdempotentR2
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftSourceTransportR14 (lowerHom)

local instance responseInvPair (gamma : ℂ ≃+* ℂ) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance responseInvPairSymm (gamma : ℂ ≃+* ℂ) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : IsIrreducible rho)
  (Xi : Representation ℂ (carrier F.phi (C.levi J) 1) (Fin d → ℂ))
  (hext : ∀ l : C.levi J, Xi (lowerHom F.phi (C.levi J) 1 l) = rho l)

/-- The source trace retains the prescribed coordinate representation. -/
def sourceCharacter : Irr (C.levi J) :=
  Irr.ofOrdinary { dimension := d, representation := rho, irreducible := hirr }

/-- The actual parabolic inflation of the same Xi, with no coordinate change. -/
def inflatedCharacter (hgeo : StandardLeviSplits C) :
    Irr (carrier F.phi (C.parabolic b J) 1) :=
  Irr.ofOrdinary {
    dimension := d
    representation := CarterOriginalAmbientCoinductionR25.sourceInflation C hgeo F J hJ Xi
    irreducible := by
      letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
        (hgeo.full J hJ).normal
      exact (CyclicLiftLeviInflationExplicitR25.inflation_irreducible_iff F.phi
        (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
        (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi).mpr
          (CyclicLiftFiniteCyclotomicModelR16.original_irreducible
            F.phi (C.levi J) 1 rho Xi hext hirr) }

variable {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  (hcusp : Cuspidal C J rho)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "geo" => standardGeometry C (hg)
local notation "Z" => standardInflated C (geo) J hJ rho
local notation "R" => CarterOriginalCommutantInterfaceR25.action C (geo) J hJ rho
local notation "CP" => CarterOriginalCommutantInterfaceR25.carrier C (geo) J hJ rho
local notation "Q" => CarterOriginalFieldOperatorR25.fieldUnit C (geo) F J hJ rho Xi hext
local notation "H" => CarterOriginalCommutantInterfaceR25.algebraCarrier C (geo) J hJ rho
local notation "Phi" => CarterOriginalCommutantInterfaceR25.realization C (geo) J hJ rho
local notation "line" => transportedLine F.phi (C.levi J) 1
  (F.levi_map J) (Subgroup.one_mem _) (orderOf F.phi) rfl (map_one F.phi)
  (Subgroup.pow_mem (C.levi J) (Subgroup.one_mem _) (orderOf F.phi))

variable (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
  w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
    C hstruct.2.2.2.2.1 (hroot hstruct) (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
  (hAmbient : BrauerRealisationInput (Ambient F.phi))
  (hHP : BrauerRealisationInput (carrier F.phi (C.parabolic b J) 1))

local notation "hcomm" => CarterOriginalCommutantInterfaceR25.field_commute
  C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
  F J hJ rho hirr hcusp Xi hext hwhole
local notation "hcov" => CarterOriginalFieldOperatorR25.field_conjugation
  C (geo) F J hJ rho Xi hext
local notation "hpow" => CarterOriginalFieldOperatorR25.field_period
  C (geo) F J hJ rho Xi hext
local notation "Comp" => HeckeCommutantIsotypicTransportR25.componentExtension
  R (Phi) Q (hcomm) F.phi (hcov) (hpow)

include hproduct htwo hunramified hequal hG1 hG2 hcusp hwhole in
/-- The fixed extension precedes sigma; upper and lower twists use one
compatible gamma and one source response, with the same eta-transported line. -/
theorem exists_character_extension (chi : Irr G)
    (hocc : Feit.characterInnerProduct (R).character (chi : G → ℂ) ≠ 0) :
    letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
    ∃ (E : Representation ℂ (Ambient F.phi) (Fin chi.realization.dimension → ℂ))
      (hEirr : IsIrreducible E),
      ∃ (e : H) (he : IsIdempotentElem e),
      IsSimpleRing he.Corner ∧
      (Phi) e = IsotypicCharacterProjectorR2.intertwiner chi.realization.representation R ∧
      ∃ pi : he.Corner, IsPrimitive pi ∧
      ∃ t : Representation.Equiv chi.realization.representation
          ((Phi) pi.val).range.toRepresentation,
      let Xhat : Irr (Ambient F.phi) := Irr.ofOrdinary
        { dimension := chi.realization.dimension, representation := E, irreducible := hEirr }
      (∀ g, E (SemidirectProduct.inl g) = chi.realization.representation g) ∧
      (∀ g, Xhat (SemidirectProduct.inl g) = chi g) ∧
      (∀ a : Subgroup.zpowers F.phi, ∀ g, chi (a.val g) = chi g) ∧
      (∀ x, (t (E (generatorElement F.phi) x) : CP) = (Units.val Q) (t x : CP)) ∧
      (∀ a, Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
          ((Comp) e he) a = Feit.characterInnerProduct (R).character (chi : G → ℂ) *
            Representation.character (k := ℂ) (V := Fin chi.realization.dimension → ℂ) E a) ∧
      ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
        FixesFieldInCyclotomicClosure (sourceCharacter C J rho hirr).field sigma →
        FixesFieldInCyclotomicClosure chi.field sigma →
        ∃ gamma : ℂ ≃+* ℂ,
          (∀ z : cyclotomicClosure, gamma (z : ℂ) = (sigma z : ℂ)) ∧
          ∃ nu : carrier F.phi (C.levi J) 1 ⧸
              (lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1) →* ℂˣ,
            (∃ A : (Fin d → ℂ) ≃ₛₗ[gamma.toRingHom] (Fin d → ℂ),
              ∀ h x, A (Xi h x) =
                (nu (QuotientGroup.mk'
                  ((lower F.phi (C.levi J)).subgroupOf (carrier F.phi (C.levi J) 1)) h) : ℂ) •
                    Xi h (A x)) ∧
            Irr.galoisConjugate hAmbient sigma Xhat =
              Xhat.twist (((line) nu).comp (QuotientGroup.mk' (normal F.phi))) ∧
            Irr.galoisConjugate hHP sigma
                (inflatedCharacter C F J hJ rho hirr Xi hext (geo)) =
              (inflatedCharacter C F J hJ rho hirr Xi hext (geo)).twist
                (((line) nu).comp ((QuotientGroup.mk' (normal F.phi)).comp
                  (Subgroup.subtype (carrier F.phi (C.parabolic b J) 1)))) := by
  classical
  letI := lowerNormal F.phi (C.levi J) 1 (F.levi_map J) (Subgroup.one_mem _)
  let tau := chi.realization.representation
  letI : IsIrreducible tau := chi.realization.irreducible
  have hocc' : Feit.characterInnerProduct (R).character tau.character ≠ 0 := by
    change Feit.characterInnerProduct (R).character chi.realization.character ≠ 0
    rw [Irr.realization_character]
    exact hocc
  have hdata :=
    CommutantIsotypicConclusionR26.exists_constituent_extension
      R Q (hcomm) F.phi (hcov) (hpow) tau hocc'
  unfold CommutantIsotypicConclusionR26.ConstituentExtension at hdata
  obtain ⟨e, he, hs, hprojector, pi, hpi, t, hEirr, hEinl, hgen, hcomponent, hreturn⟩ := hdata
  let E := HeckeCommutantIsotypicTransportR25.namedExtension
    R (Phi) Q (hcomm) F.phi (hcov) (hpow) tau e he pi t
  have hchar (g : G) : E.character (SemidirectProduct.inl g) = chi g := by
    have hEinlE : E (SemidirectProduct.inl g) = tau g := hEinl g
    exact (congrArg (LinearMap.trace ℂ (Fin chi.realization.dimension → ℂ)) hEinlE).trans
      (congrFun chi.realization_character g)
  have hinvariant (a : Subgroup.zpowers F.phi) (g : G) : chi (a.val g) = chi g := by
    have hc : (SemidirectProduct.inl (a.val g) : Ambient F.phi) =
        SemidirectProduct.inr a * SemidirectProduct.inl g *
          (SemidirectProduct.inr a)⁻¹ := by
      have hc0 : (SemidirectProduct.inl (a.val g) : Ambient F.phi) =
          SemidirectProduct.inr a * SemidirectProduct.inl g * SemidirectProduct.inr a⁻¹ :=
        SemidirectProduct.inl_aut (φ := Subgroup.subtype (Subgroup.zpowers F.phi)) a g
      exact hc0.trans (congrArg
        (fun z : Ambient F.phi => SemidirectProduct.inr a * SemidirectProduct.inl g * z)
        (map_inv (SemidirectProduct.inr : Subgroup.zpowers F.phi →* Ambient F.phi) a))
    calc
      chi (a.val g) = E.character (SemidirectProduct.inl (a.val g)) := (hchar _).symm
      _ = E.character (SemidirectProduct.inr a * SemidirectProduct.inl g *
          (SemidirectProduct.inr a)⁻¹) := congrArg E.character hc
      _ = E.character (SemidirectProduct.inl g) := E.char_conj _ _
      _ = chi g := hchar g
  have hcomponent' (a : Ambient F.phi) :
      Representation.character (k := ℂ) (V := LinearMap.range ((Phi) e).toLinearMap)
        ((Comp) e he) a = Feit.characterInnerProduct (R).character (chi : G → ℂ) *
          Representation.character (k := ℂ) (V := Fin chi.realization.dimension → ℂ) E a := by
    have htau : tau.character = (chi : G → ℂ) := chi.realization_character
    exact (hcomponent a).trans
      (congrArg (fun z : ℂ => z * E.character a)
        (congrArg (Feit.characterInnerProduct (R).character) htau))
  refine ⟨E, hEirr, e, he, hs, hprojector, pi, hpi, t,
    hEinl, hchar, hinvariant, hgen, hcomponent', ?_⟩
  intro sigma hfixLambda hfixChi
  obtain ⟨gamma, hgamma⟩ := CyclotomicComplexAutomorphismR25.exists_extension sigma
  have hfixRho : ∀ l, gamma (rho.character l) = rho.character l :=
    CyclotomicComplexCharacterCompatibilityR25.fixes_character sigma gamma hgamma
      (sourceCharacter C J rho hirr) hfixLambda
  have hfixTau (g : G) : gamma (tau.character g) = tau.character g := by
    change gamma (chi.realization.character g) = chi.realization.character g
    rw [Irr.realization_character]
    exact CyclotomicComplexCharacterCompatibilityR25.fixes_character
      sigma gamma hgamma chi hfixChi g
  obtain ⟨nu, A, AC, hXi, hvalue, hnormal, hQ, hE⟩ :=
    CarterOriginalFieldResponseR25.exists_return C (geo) F J hJ rho hirr Xi hext gamma hfixRho
  obtain ⟨T, hT, htrace⟩ := hreturn gamma AC hnormal ((line) nu) hQ hfixTau
  refine ⟨gamma, hgamma, nu, ⟨A, hXi⟩, ?_, ?_⟩
  · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
      sigma gamma hgamma hAmbient _ _).mpr
    exact htrace
  · apply (CyclotomicComplexCharacterCompatibilityR25.galois_twist_iff
      sigma gamma hgamma hHP _ _).mpr
    intro a
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((geo).full J hJ).normal
    exact CyclicLiftLeviInflationExplicitR25.inflation_character_return F.phi
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      ((geo).full J hJ).disjoint ((geo).full J hJ).product
      (F.parabolic_map b J) (F.levi_map J) (F.radical_map b J) Xi nu gamma A hXi a

end Feit.CarterOriginalCharacterExtensionR25
