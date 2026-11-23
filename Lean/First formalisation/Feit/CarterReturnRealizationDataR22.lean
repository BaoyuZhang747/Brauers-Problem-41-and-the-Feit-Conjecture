import Feit.CarterCoefficientRealizationOfReturnR19
import Feit.RetainedSemiringRealizationR22

/-! Retain ONE supplied-return realization family, including both its complex
and coefficient-field realizations and their complete scalar-extension square.
The algebraic carriers use small generic records; original proof obligations
are retained separately in Facts. The constructor eliminates the existing
existential only into Nonempty and makes no global or second family choice. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterReturnRealizationDataR22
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
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local notation "comparison" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ


local notation "X₀" => MonoidHom.comp rho
  (LeviSplit.projection (LeviGeometry.full (hg) b J hJ))
local notation "R" => Representation.coind (Subgroup.subtype (C.parabolic b J)) (X₀)
local notation "matrixOf" => matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho

variable (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
  (W :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J)
      (CarterSourceFieldCharacterR15.representative_normalizes C
        (And.left (And.right (And.right (And.right (And.right hstruct)))))
        (hroot hstruct) J u hu)
    CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl)

/-- The data-valued geometric choices, with the two proofs defining their matrix. -/
abbrev Shape :=
  Σ T : Finset (X ⧸ C.rootSpan J),
    Σ h : { hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho //
      LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)) },
      CoxeterSystem (matrixOf T h.val h.property) (InvolutionWordLengthR17.generated
        (simple C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T h.val))

abbrev Seed := RetainedScalarRealizationR22.FamilySeed
  (Shape C hstruct hroot hlevi J rho) (fun s => s.1)
  (Representation.IntertwiningMap (R) (R)) (Module.End ℂ (CP))ˣ

/-- The original scalar maps instantiate the abstract compatibility square. -/
abbrev Pair (core : Seed C hstruct hroot hlevi J hJ rho) :=
  RetainedSemiringRealizationR22.Realizations K ℂ
    (CoxeterHeckePresentationR2.Algebra K
      (matrixOf core.shape.1 core.shape.2.1.val core.shape.2.1.property)
      (fun i => (core.param i : K)))
    (CoxeterHeckePresentationR2.Algebra ℂ
      (matrixOf core.shape.1 core.shape.2.1.val core.shape.2.1.property)
      (fun i => algebraMap K ℂ (core.param i : K)))
    (Representation.IntertwiningMap (RK) (RK))
    (Representation.IntertwiningMap (R) (R))
    (HeckeScalarExtensionR18.scalarExtension K ℂ
      (matrixOf core.shape.1 core.shape.2.1.val core.shape.2.1.property)
      (fun i => (core.param i : K))).toLinearMap
    (comparison).toLinearMap

/-- Every remaining field is a proof about the same explicit core and pair.
The three new dependent binders hrays/hM/hp range over proofs. Existentials
inside the original hadapt/haction propositions remain unchanged. -/
def Facts (core : Seed C hstruct hroot hlevi J hJ rho)
    (pair : Pair C hstruct hroot hlevi F J hJ u rho hirr Xi hext hB core) : Prop :=
  let T := core.shape.1
  let hTall := core.shape.2.1.val
  let hlin := core.shape.2.1.property
  let cs := core.shape.2.2
  let A := core.A
  let param := core.param
  let Q := core.Q
  let tau := core.tau
  let Phi := pair.Phi
  let Psi := pair.Psi
  ∃ (hrays : ∀ q ∈ T, ExtremePositiveRay
    (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q),
  (∀ i : T, cs.simple i =
    generator C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall i) ∧
  (∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho) ∧
  (Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) =
    rootSpace C (hg) (allBaseChoices C) J rho) ∧
  (∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
    NonnegativeCombination T q) ∧
  (generatorSubgroup C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T =
    CarterGammaSimpleFamilyR17.reflectionSubgroup
      C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho) ∧
  (∀ a ∈ Gamma C (hg) (allBaseChoices C) J rho, relativeRoot C J a ∈ T →
    ∃ beta : P.Base, insert a J ⊆ beta.support ∧
      ∀ c ∈ Gamma C (hg) (allBaseChoices C) J rho, beta.IsPos c ↔ b.IsPos c) ∧
  (∀ i : T,
    A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) (X₀)
      (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
        (allBaseChoices C) J rho i (hTall i i.property))) ∧
    A i ≠ 0 ∧ 1 < param i ∧
    (A i).toLinearMap * (A i).toLinearMap =
      ((param i : ℂ) - 1) • (A i).toLinearMap + (param i : ℂ) •
        (1 : Module.End ℂ (Representation.coindV (C.parabolic b J).subtype (X₀))) ∧
    LinearIndependent ℂ ![(A i).toLinearMap, 1]) ∧
  (∀ i j : T,
    CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.braidWord (matrixOf T hTall hlin) i j) =
      CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.braidWord (matrixOf T hTall hlin) j i)) ∧
  (∀ i j : T, ¬Even (matrixOf T hTall hlin i j) → param i = param j) ∧
  (Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
    (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z) ∧
  (Q ^ r = 1) ∧
  (∀ i : T,
    (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
      c • (tau i : X ⧸ C.rootSpan J)) ∧
    Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
    param i = param (tau i)) ∧
  ∃ (hM : ∀ i j, matrixOf T hTall hlin (tau i) (tau j) = matrixOf T hTall hlin i j),
  ∃ (hp : ∀ i, param (tau i) = param i),
  (∀ i : T, Phi (CoxeterHeckePresentationR2.generator ℂ
    (matrixOf T hTall hlin) (fun i : T => algebraMap K ℂ (param i : K)) i) = A i) ∧
  (∀ x, Q.val.comp ((Phi x).toLinearMap.comp Q.inv) =
    (Phi (HeckeDiagramAutomorphismR18.automorphism ℂ (matrixOf T hTall hlin)
      (fun i : T => algebraMap K ℂ (param i : K)) tau hM
      (fun i => congrArg (fun a : ℚ => algebraMap K ℂ (a : K)) (hp i)) x)).toLinearMap) ∧
  (∀ i : T,
    (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.1 = param i) ∧
  (∀ i : T,
    (Psi (CoxeterHeckePresentationR2.generator K (matrixOf T hTall hlin)
      (fun i : T => (param i : K)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2)

structure Data where
  core : Seed C hstruct hroot hlevi J hJ rho
  realizations : Pair C hstruct hroot hlevi F J hJ u rho hirr Xi hext hB core
  facts : Facts C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
    r horder hweyl W core realizations

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem nonempty_data_for_return :
    Nonempty (Data C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB
      r horder hweyl W) := by
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  have hreal := CarterCoefficientRealizationOfReturnR19.exists_for_return
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole r horder hweyl W
  obtain ⟨T, hTall, hlin, hrays, cs, hcs, hT, hspan, hcone, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
    Phi, hPhi, hPhiAction, Psi, hparam, hPsi, hSquare⟩ := hreal
  let core : Seed C hstruct hroot hlevi J hJ rho :=
    { shape := ⟨T, ⟨hTall, hlin⟩, cs⟩, A := A, param := param, Q := Q, tau := tau }
  let pair : Pair C hstruct hroot hlevi F J hJ u rho hirr Xi hext hB core :=
    { Phi := Phi, Psi := Psi, square := hSquare }
  refine ⟨⟨core, pair, ?_⟩⟩
  exact ⟨hrays, hcs, hT, hspan, hcone, hgroup, hadapt, hA, hbraid, hodd,
    hQ, hQr, haction, hM, hp, hPhi, hPhiAction, hparam, hPsi⟩

end Feit.CarterReturnRealizationDataR22
