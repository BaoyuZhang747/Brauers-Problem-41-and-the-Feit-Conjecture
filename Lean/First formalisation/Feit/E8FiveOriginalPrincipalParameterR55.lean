import Feit.CarterPrincipalOriginalFieldParameterR21
import Feit.CarterIntrinsicPositiveGeneratorR17
import Feit.E8FivePrincipalLowerSourceR55
import Feit.CoxeterHeckePresentationR2

/-! Parameters of the already selected principal coefficient family.
The actual Psi generator satisfies its Hecke quadratic. Replacing only the
rational parameter coordinate preserves the existing normalization's unit,
operator, support and coefficient returns. The retained intrinsic positive
generator on the SAME ray and R21 parameter comparison then identify both
parameters with card(k). No second W, simple family, Psi or Xi is selected.
Original root/HC/label/actor population remains separate. -/
noncomputable section
open scoped Classical
namespace Feit.E8FiveOriginalPrincipalParameterR55
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterOffGammaRawReverseR15 CarterGammaCanonicalReflectionR17

private theorem psi_generator_quadratic
    {K H V J : Type*} [Field K] [Group H]
    [AddCommGroup V] [Module K V]
    (M : CoxeterMatrix J) (q : J → K) (rho : Representation K H V)
    (Psi : CoxeterHeckePresentationR2.Algebra K M q ≃ₐ[K]
      Representation.IntertwiningMap rho rho) (i : J) :
    (Psi (CoxeterHeckePresentationR2.generator K M q i)).toLinearMap ^ 2 =
      (q i - 1) • (Psi (CoxeterHeckePresentationR2.generator K M q i)).toLinearMap +
      q i • (1 : Module.End K V) := by
  have hq : CoxeterHeckePresentationR2.generator K M q i *
      CoxeterHeckePresentationR2.generator K M q i =
      (q i - 1) • CoxeterHeckePresentationR2.generator K M q i + q i • 1 := by
    simpa only [_root_.Algebra.smul_def, map_sub, map_one, mul_one] using
      CoxeterHeckePresentationR2.generator_sq K M q i
  have hm := congrArg Psi hq
  simp only [map_mul, map_add, map_smul, map_one] at hm
  have hl := congrArg Representation.IntertwiningMap.toLinearMap hm
  have hone : (1 : Representation.IntertwiningMap rho rho).toLinearMap =
      (1 : Module.End K V) := rfl
  simpa only [pow_two, Representation.IntertwiningMap.coe_mul,
    Representation.IntertwiningMap.add_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_smul, hone] using hl

private def ParameterQuadratic {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (q : ℚ) (A : Module.End K V) : Prop :=
  A ^ 2 = ((q : K) - 1) • A + (q : K) • 1

/-- Transport the quadratic while the coefficient field and carrier are abstract. -/
private theorem psi_to_quadratic
    {K H V J : Type*} [Field K] [Group H]
    [AddCommGroup V] [Module K V]
    (M : CoxeterMatrix J) (q : J → ℚ) (rho : Representation K H V)
    (Psi : CoxeterHeckePresentationR2.Algebra K M (fun i => (q i : K)) ≃ₐ[K]
      Representation.IntertwiningMap rho rho) (i : J) (A : Module.End K V)
    (hA : (Psi (CoxeterHeckePresentationR2.generator K M
      (fun j => (q j : K)) i)).toLinearMap = A) : ParameterQuadratic (q i) A := by
  have hq : ParameterQuadratic (q i)
      (Psi (CoxeterHeckePresentationR2.generator K M (fun j => (q j : K)) i)).toLinearMap :=
    psi_generator_quadratic M (fun j => (q j : K)) rho Psi i
  exact (congrArg (ParameterQuadratic (q i)) hA).mp hq

namespace Primitive

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
  (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C)
  (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo) (standardLongest C longest))
  (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
    (standardLongest C longest))
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
  (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
  (F : FieldAction C pin) (hpfield : orderOf (p : ZMod 5) = 4)
  (hfour : 4 ∣ orderOf F.phi)
  (lam : C.levi ∅ →* ℂˣ) (horder : orderOf lam = 5)
  (phi : MulAut G) (n0 : G)
  (Xi : Representation ℂ (CyclicLiftQuotientR14.carrier phi (C.levi ∅) n0) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom phi (C.levi ∅) n0 l) =
      linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput (CyclicLiftQuotientR14.carrier phi (C.levi ∅) n0))

local notation "ND" => CarterFiniteModelExtremeDataR18.NormalizationData
  C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
  (linearCharacterRepresentation_irreducible lam) hB hgeo (Finset.empty_subset _)
include hSimple hBN hroot htwo hunramified hequal pin hproduct hcomm hG1 hG2 horder F hpfield hfour in
private theorem parameter_eq_card_of_valid_operator
    (q : X ⧸ C.rootSpan ∅)
    (hq : q ∈ relativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam))
    (hextreme : PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C hgeo longest ∅ (linearCharacterRepresentation lam)) q)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ))
    (t : ND)
    (ht : CarterFiniteModelExtremeDataR18.Valid
      C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
      (linearCharacterRepresentation_irreducible lam) hB hBN hroot hgeo longest
      (Finset.empty_subset _) q hq t)
    (parameter : ℚ) (hpos : 1 < parameter)
    (hquad : ParameterQuadratic parameter t.2.2.2) :
    t.2.2.1 = (Fintype.card k : ℚ) ∧ parameter = (Fintype.card k : ℚ) := by
  let t' : ND := (t.1, t.2.1, parameter, t.2.2.2)
  have ht' : CarterFiniteModelExtremeDataR18.Valid
      C ∅ phi n0 (linearCharacterRepresentation lam) Xi hext
      (linearCharacterRepresentation_irreducible lam) hB hBN hroot hgeo longest
      (Finset.empty_subset _) q hq t' := by
    obtain ⟨hw, hS, hc, _, heq, _, hfixed⟩ := ht
    exact ⟨hw, hS, hc, hpos, heq, hquad, hfixed⟩
  obtain ⟨g, hgen⟩ := (CarterIntrinsicPositiveGeneratorR17.exists_unique_generator
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    ∅ (Finset.empty_subset _) (linearCharacterRepresentation lam)
    (linearCharacterRepresentation_irreducible lam)
    (E8FivePrincipalLowerSourceR55.principal_cuspidal C lam)
    q hq hextreme z hz).exists
  obtain ⟨w, i, hwall, hp⟩ :=
    CarterPrincipalExtremeFieldModelParameterR21.exists_target_parameters
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      F hpfield hfour lam horder phi n0 Xi hext hB q hq hextreme z hz
  have hOld := hp t ht g.1 hgen.1 g.2 hgen.2.2.1 hgen.2.2.2
  have hNew := hp t' ht' g.1 hgen.1 g.2 hgen.2.2.1 hgen.2.2.2
  exact ⟨hOld.1, hNew.1⟩

end Primitive

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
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
  (F : FieldAction C pin) (hpfield : orderOf (p : ZMod 5) = 4)
  (hfour : 4 ∣ orderOf F.phi) (u : D.W) (hu : C.imageSimple u ∅ = ∅)
  (lam : C.levi ∅ →* ℂˣ) (hlam : orderOf lam = 5)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi ∅,
    Xi (CyclicLiftSourceTransportR14.lowerHom F.phi (C.levi ∅)
      (C.representative u) l) = linearCharacterRepresentation lam l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u)))
  (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  [hN : ((CyclicLiftGeometryR14.lower F.phi (C.levi ∅)).subgroupOf
    (CyclicLiftQuotientR14.carrier F.phi (C.levi ∅) (C.representative u))).Normal]

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => linearCharacterRepresentation lam
local notation "X₀" => MonoidHom.comp (rho)
  (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _)))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b ∅)) (X₀)

local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi ∅) (C.representative u) (rho) Xi hext
    (linearCharacterRepresentation_irreducible lam) hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi ∅) (C.representative u) (rho) Xi hext
    (linearCharacterRepresentation_irreducible lam) hB
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b ∅))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b ∅ (Finset.empty_subset _))))

set_option maxHeartbeats 800000 in
include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfour in
/-- The two parameters agree on each SAME selected generator; both equal card(k).
The supplied data are the actual coefficient family, not a field/return outcome. -/
theorem same_family_parameters_eq_card
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) ∅ (rho))
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) ∅ (rho)) q)
    (M : CoxeterMatrix T) (param : T → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
      Representation.IntertwiningMap (RK) (RK))
    (hpos : ∀ i : T, 1 < param i)
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator K M (fun j => (param j : K)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2)
    (a : T) :
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.1 =
      (Fintype.card k : ℚ) ∧ param a = (Fintype.card k : ℚ) := by
  have hq := psi_to_quadratic M param (RK) Psi a
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩).2.2.2
    (hPsi a)
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  exact Primitive.parameter_eq_card_of_valid_operator
    C (hBN) (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) F hpfield hfour lam hlam F.phi (C.representative u)
    Xi hext hB a.val (hTall a a.property) (hrays a a.property)
    W.extension.z W.extension.z_square
    (W.normalizations.data ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (W.normalizations.valid ⟨a.val, hTall a a.property, hrays a a.property⟩)
    (param a) (hpos a) hq

include hSimple hproduct htwo hunramified hequal hG1 hG2 hlam hpfield hfour in
/-- The original square root already stored in W is the anchor for this family. -/
theorem same_family_square_anchor
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F ∅ (Finset.empty_subset _) u hu (rho)
      (linearCharacterRepresentation_irreducible lam) Xi hext hB r horder hweyl)
    (T : Finset (X ⧸ C.rootSpan ∅))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) ∅ (rho))
    (hrays : ∀ q ∈ T, PositiveExtremeRayR17.ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) ∅ (rho)) q)
    (M : CoxeterMatrix T) (param : T → ℚ)
    (Psi : CoxeterHeckePresentationR2.Algebra K M (fun i => (param i : K)) ≃ₐ[K]
      Representation.IntertwiningMap (RK) (RK))
    (hpos : ∀ i : T, 1 < param i)
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator K M (fun j => (param j : K)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2)
    (a : T) : param a = W.extension.z ^ 2 := by
  have hp := same_family_parameters_eq_card C hstruct hroot hlevi hproduct
    htwo hunramified hequal hG1 hG2 F hpfield hfour u hu lam hlam Xi hext hB
    r horder hweyl W T hTall hrays M param Psi hpos hPsi a
  exact hp.2.trans W.extension.z_square.symm

end Feit.E8FiveOriginalPrincipalParameterR55
