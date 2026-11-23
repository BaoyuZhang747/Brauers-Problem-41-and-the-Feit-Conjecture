import Feit.CarterOriginalHeckeRealizationR18
import Feit.CarterOriginalFixedCyclicReturnR24

/-! Retain one original normalized Hecke family and its fixed cyclic extension. The original
family is constructed here once, not supplied as a new manuscript assumption.
The coefficient/component conclusion is a separate consumer; this construction
does not assert the complete manuscript endpoint. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPositiveTransportFamilyR24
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

/-- Data already constructed from the original hypotheses, retained together
before any coefficient automorphism or simple component is chosen. -/
structure TransportFamily (z : ℚ) (r : ℕ) where
  T : Finset (X ⧸ C.rootSpan J)
  hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho
  hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J))
  positive : ∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho
  extreme : ∀ q ∈ T,
    ExtremePositiveRay (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q
  A : T → Representation.IntertwiningMap R R
  parameter : T → ℚ
  supported : ∀ i : T,
    A i ∈ CarterCoefficientSupportSpaceR16.supportSpace
      (C.parabolic b J) (CarterSplitRootCarrierR14.inflated C (hg) J hJ rho)
      (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
        (allBaseChoices C) J rho i (hTall i i.property)))
  nonzero : ∀ i, A i ≠ 0
  positive_parameter : ∀ i, 1 < parameter i
  quadratic : ∀ i, (A i).toLinearMap * (A i).toLinearMap =
    (((parameter i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
      ((parameter i : ℚ) : ℂ) • (1 : Module.End ℂ CP)
  independent : ∀ i, LinearIndependent ℂ ![(A i).toLinearMap, 1]
  Q : (Module.End ℂ CP)ˣ
  Q_value : Q.val = CarterOriginalCorrectedPeriodR16.corrected
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext z
  Q_period : Q ^ r = 1
  tau : Equiv.Perm T
  root_action : ∀ i : T, ∃ c : ℚ, 0 < c ∧
    relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) = c • (tau i : X ⧸ C.rootSpan J)
  generator_action : ∀ i,
    Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap
  matrix_preserved : ∀ i j,
    matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho
      T hTall hlin (tau i) (tau j) =
    matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho
      T hTall hlin i j
  parameter_preserved : ∀ i, parameter (tau i) = parameter i
  Phi : CoxeterHeckePresentationR2.Algebra ℂ
      (matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      (fun i => (parameter i : ℂ)) ≃ₐ[ℂ] Representation.IntertwiningMap R R
  Phi_generator : ∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ
      (matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      (fun i => (parameter i : ℂ)) i) = A i
  Phi_action : ∀ x,
    Q.val.comp ((Phi x).toLinearMap.comp Q.inv) =
      (Phi (HeckeDiagramAutomorphismR18.automorphism ℂ
        (matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
        (fun i => (parameter i : ℂ)) tau matrix_preserved
        (fun i => congrArg (fun a : ℚ => (a : ℂ)) (parameter_preserved i)) x)).toLinearMap

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive hwhole in
/-- Choose the original full Hecke realization once. Every later response and
component uses this same family and the same literal corrected operator. -/
theorem exists_transport_family (r : ℕ) (horder : orderOf F.phi = r)
    (hweyl : u ^ r = 1) (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    Nonempty (TransportFamily C hstruct hroot hlevi F J hJ u hu rho Xi hext z r) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := ((hg).full b J hJ).normal
  obtain ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
      A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
      EQ, EC, hEQ, hEC, hdeltaQ, hdeltaC, heqQ, heqC, hECinj, Phi, hPhi, hPhiGen, hPhiAct⟩ :=
    CarterOriginalHeckeRealizationR18.exists_equivariant_hecke_realization
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive hwhole r horder hweyl z hz
  exact ⟨{
    T := T
    hTall := hTall
    hlin := hlin
    positive := hT
    extreme := hrays
    A := A
    parameter := param
    supported := fun i => (hA i).1
    nonzero := fun i => (hA i).2.1
    positive_parameter := fun i => (hA i).2.2.1
    quadratic := fun i => (hA i).2.2.2.1
    independent := fun i => (hA i).2.2.2.2
    Q := Q
    Q_value := hQ
    Q_period := hQr
    tau := tau
    root_action := fun i => (haction i).1
    generator_action := fun i => (haction i).2.1
    matrix_preserved := hM
    parameter_preserved := hp
    Phi := Phi
    Phi_generator := hPhiGen
    Phi_action := hPhiAct }⟩

variable (r : ℕ) (horder : orderOf F.phi = r) (z : ℚ)
  (W : TransportFamily C hstruct hroot hlevi F J hJ u hu rho Xi hext z r)

/-- One actual induced extension, defined before all coefficient responses. -/
def inducedExtension : Representation ℂ (CyclicAutomorphismAmbient.Ambient F.phi) CP :=
  CarterOriginalFixedCyclicReturnR24.extension
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext
    r horder z W.Q W.Q_value W.Q_period

theorem inducedExtension_inl (g : G) :
    inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext r horder z W
      (SemidirectProduct.inl g) = R g :=
  CarterOriginalFixedCyclicReturnR24.extension_inl
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext
    r horder z W.Q W.Q_value W.Q_period g

theorem inducedExtension_generator :
    inducedExtension C hstruct hroot hlevi F J hJ u hu rho Xi hext r horder z W
      (CyclicAutomorphismRepresentationR14.generatorElement F.phi) = W.Q.val :=
  CarterOriginalFixedCyclicReturnR24.extension_generator
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) F J hJ u hu rho Xi hext
    r horder z W.Q W.Q_value W.Q_period

end Feit.CarterPositiveTransportFamilyR24
