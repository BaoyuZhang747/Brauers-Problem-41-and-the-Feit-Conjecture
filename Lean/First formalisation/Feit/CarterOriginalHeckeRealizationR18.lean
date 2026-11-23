import Feit.CarterOriginalHeckeActionR18
import Feit.CarterNormalizedHeckeRepresentationR18
import Feit.IntertwinerImageRecognitionR18

/-! Under the manuscript whole-reflection hypothesis, the SAME original
complex evaluator is the full self-intertwiner algebra. The original
Coxeter family, rational diagram and corrected unit are retained. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalHeckeRealizationR18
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

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive hwhole in
theorem exists_equivariant_hecke_realization
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
      (allBaseChoices C) J rho T hTall hlin
    ∃ cs : CoxeterSystem M (InvolutionWordLengthR17.generated
      (simple C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall)),
      (∀ i : T, cs.simple i =
        generator C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
          (allBaseChoices C) J rho T hTall i) ∧
      (∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho) ∧
      Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) =
        rootSpace C (hg) (allBaseChoices C) J rho ∧
      (∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
        NonnegativeCombination T q) ∧
      (∀ q ∈ T, ExtremePositiveRay
        (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q) ∧
      generatorSubgroup C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T =
        CarterGammaSimpleFamilyR17.reflectionSubgroup
          C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho ∧
      (∀ a ∈ Gamma C (hg) (allBaseChoices C) J rho, relativeRoot C J a ∈ T →
        ∃ beta : P.Base, insert a J ⊆ beta.support ∧
          ∀ c ∈ Gamma C (hg) (allBaseChoices C) J rho, beta.IsPos c ↔ b.IsPos c) ∧
      ∃ A : T → Representation.IntertwiningMap R R, ∃ param : T → ℚ,
        (∀ i : T,
          A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
            (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
              (allBaseChoices C) J rho i (hTall i i.property))) ∧
          A i ≠ 0 ∧ 1 < param i ∧
          (A i).toLinearMap * (A i).toLinearMap =
            (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
              ((param i : ℚ) : ℂ) • (1 : Module.End ℂ
                (Representation.coindV (C.parabolic b J).subtype X₀)) ∧
          LinearIndependent ℂ ![(A i).toLinearMap, 1]) ∧
        (∀ i j : T,
          CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M i j) =
            CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M j i)) ∧
        (∀ i j : T, ¬Even (M i j) → param i = param j) ∧
        ∃ Q : (Module.End ℂ CP)ˣ, ∃ tau : Equiv.Perm ↥T,
          Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
            (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
          (∀ i : T,
            (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
              c • (tau i : X ⧸ C.rootSpan J)) ∧
            Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
            param i = param (tau i)) ∧
          ∃ hM : ∀ i j, M (tau i) (tau j) = M i j,
          ∃ hp : ∀ i, param (tau i) = param i,
          let q : T → ℂ := fun i => (param i : ℂ)
          let hpC : ∀ i, q (tau i) = q i := fun i => congrArg (fun a : ℚ => (a : ℂ)) (hp i)
          let deltaQ := HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp
          let deltaC := HeckeDiagramAutomorphismR18.automorphism ℂ M q tau hM hpC
          ∃ EQ : CoxeterHeckePresentationR2.Algebra ℚ M param →ₐ[ℚ] Module.End ℂ CP,
          ∃ EC : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] Module.End ℂ CP,
            (∀ i, EQ (CoxeterHeckePresentationR2.generator ℚ M param i) =
              (A i).toLinearMap) ∧
            (∀ i, EC (CoxeterHeckePresentationR2.generator ℂ M q i) =
              (A i).toLinearMap) ∧
            (∀ i, deltaQ (CoxeterHeckePresentationR2.generator ℚ M param i) =
              CoxeterHeckePresentationR2.generator ℚ M param (tau i)) ∧
            (∀ i, deltaC (CoxeterHeckePresentationR2.generator ℂ M q i) =
              CoxeterHeckePresentationR2.generator ℂ M q (tau i)) ∧
            (∀ x, Q.val.comp ((EQ x).comp Q.inv) = EQ (deltaQ x)) ∧
            (∀ x, Q.val.comp ((EC x).comp Q.inv) = EC (deltaC x)) ∧
            Function.Injective EC ∧
            ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ M q ≃ₐ[ℂ]
                Representation.IntertwiningMap R R,
              (∀ x, (Phi x).toLinearMap = EC x) ∧
              (∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ M q i) = A i) ∧
              (∀ x, Q.val.comp ((Phi x).toLinearMap.comp Q.inv) =
                (Phi (deltaC x)).toLinearMap) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  letI : Representation.IsIrreducible rho := hirr
  dsimp only
  obtain ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
      A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
      EQ, EC, hEQ, hEC, hdeltaQ, hdeltaC, heqQ, heqC⟩ :=
    CarterOriginalHeckeActionR18.exists_equivariant_hecke_action
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho T hTall hlin
  let q : T → ℂ := fun i => (param i : ℂ)
  let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
  let R₀ := Representation.coind (C.parabolic b J).subtype Z
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨f, hfgen, hfinj, hfull⟩ :=
    CarterNormalizedHeckeRepresentationR18.exists_faithful_realization
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
      hstruct hG1 hG2 J hJ rho hcusp z hz T hTall hrays hgen hlin
      A (fun i => (hA i).1) (fun i => (hA i).2.1) param
      (fun i => (hA i).2.2.1) (fun i => (hA i).2.2.2.1)
      (fun i => (hA i).2.2.2.2)
  have hfeq : f = EC := by
    apply RingQuot.ringQuot_ext' ℂ f EC
    apply FreeAlgebra.hom_ext
    funext i
    exact (hfgen i).trans (hEC i).symm
  have hECinj : Function.Injective EC := by
    rw [← hfeq]
    exact hfinj
  have hrange : LinearMap.range EC.toLinearMap =
      LinearMap.range (Representation.IntertwiningMap.toLinearMapl (ρ := R₀) (σ := R₀)) := by
    rw [← hfeq]
    exact hfull hwhole
  let Phi := IntertwinerImageRecognitionR18.equiv R₀ EC hECinj hrange
  refine ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
    EQ, EC, hEQ, hEC, hdeltaQ, hdeltaC, heqQ, heqC, hECinj, Phi, ?_, ?_, ?_⟩
  · exact IntertwinerImageRecognitionR18.equiv_toLinearMap R₀ EC hECinj hrange
  · intro i
    apply Representation.IntertwiningMap.ext
    exact (IntertwinerImageRecognitionR18.equiv_toLinearMap R₀ EC hECinj hrange _).trans (hEC i)
  · intro x
    have hPhi (y) : (Phi y).toLinearMap = EC y :=
      IntertwinerImageRecognitionR18.equiv_toLinearMap R₀ EC hECinj hrange y
    exact (congrArg (fun B : Module.End ℂ CP => Q.val.comp (B.comp Q.inv))
      (hPhi x)).trans ((heqC x).trans (hPhi _).symm)

end Feit.CarterOriginalHeckeRealizationR18
