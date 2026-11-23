import Feit.CarterOriginalNormalizedFamilyR17
import Feit.CarterGammaCoxeterSystemR18
import Feit.CarterNormalizedOperatorBraidR18

/-! The original hypotheses give one actual Coxeter family, its positive
normalized support operators, honest braid relations and the SAME corrected
field unit. No family, Coxeter system or operator relation is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalCoxeterFamilyR18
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

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_equivariant_coxeter_family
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
          ∀ i : T,
            (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
              c • (tau i : X ⧸ C.rootSpan J)) ∧
            Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
            param i = param (tau i) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  letI : Representation.IsIrreducible rho := hirr
  dsimp only
  obtain ⟨T, hTall, hT, hlin, hspan, hgen, hrays, hgroup, hadapt,
      A, param, hA, Q, tau, hQ, hQr, haction⟩ :=
    CarterOriginalNormalizedFamilyR17.exists_equivariant_family
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho T hTall hlin
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  have hbraid := CarterNormalizedOperatorBraidR18.alternating_eq
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
    hstruct hG1 hG2 J hJ rho hcusp z hz T hTall hrays hgen
    A (fun i => (hA i).1) (fun i => (hA i).2.1) param
    (fun i => (hA i).2.2.1) (fun i => (hA i).2.2.2.1)
    (fun i => (hA i).2.2.2.2)
  refine ⟨T, hTall, hlin,
    CarterGammaCoxeterSystemR18.system C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
      (allBaseChoices C) J hJ rho T hTall hlin hrays hgen,
    ?_, hT, hspan, hgen, hrays, hgroup, hadapt, A, param, hA, ?_, ?_,
    Q, tau, hQ, hQr, haction⟩
  · exact CarterGammaCoxeterSystemR18.system_simple
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      J hJ rho T hTall hlin hrays hgen
  · intro i j
    change CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.alternatingWord i j (M i j)) =
      CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
        (CoxeterSystem.alternatingWord j i (M j i))
    rw [M.symmetric j i]
    exact (hbraid i j).1
  · intro i j hij
    exact (hbraid i j).2 hij

end Feit.CarterOriginalCoxeterFamilyR18
