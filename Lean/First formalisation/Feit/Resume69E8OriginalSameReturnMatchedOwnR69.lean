import Feit.AxiomGate
import Feit.E8OriginalSameReturnMatchedR69

/-! Fresh complete SAME-return matched-pair contract. The explicit independent
original B91 telescope is extended only by the six existing C inputs, with the
literal prescribed-character matched-pair result. Four rigid original domain
levels are retained; the matched constituent provider is used at Type0.
A single bounded VALUE-only raw walk checks the B91 application and four
original slots of the matched provider. It does not infer types under unopened
existential binders, expand imported bodies, or certify every matched argument.
Complete source and actual BODY review retain those obligations. -/
noncomputable section
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E8OriginalSameReturnMatchedOwnR69
universe uI uX uY uk
open Representation CoxeterHeckePresentationR2 RationalHeckeCornerR2
open MatrixComponentRangeR14 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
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


section InverseInstances
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma
private def expectedResult
  {G : Type} {I : Type uI} {X : Type uX} {Y : Type uY} [Group G] [Fintype G] [Fintype I]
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
  {k : Type uk} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (Kalg : Type) [Field Kalg]
  (Dstar : Grp (Over (Spec (CommRingCat.of Kalg))))
  (L : AddSubgroup TypeA4PairGlueLatticeR20.WeightPair)
  (coordinates : E8A4PairCentralIsogenyStatementR57.TorusCoordinates Kalg L Dstar)
  (sD : AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X))
  (hinput : E8OriginalPrincipalRootDictionaryR57.OriginalPrincipalRootInput
    Kalg Dstar L coordinates C (original_geometry C hstruct hroot hlevi) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction)
  (hpointOrder : orderOf sD = 5)
  (Qroot : RootPairing
    {a : I // E8OriginalPrincipalRootDictionaryR57.rootValue
      Kalg Dstar L coordinates (rootStar a) sD = 1} ℚ X Y)
  (betaRoot : Qroot.Base)
  (hQroot : ∀ a, Qroot.root a = P.root a.val)
  (hrootPositive : ∀ a, betaRoot.IsPos a ↔ b.IsPos a.val)
  [hQcrystal : Qroot.IsCrystallographic]
  [hQreduced : Qroot.IsReduced]
  (coordinate : X →ₗ[ℚ] E8A4RestrictedPositiveSupportR58.V)
  (hinj : Function.Injective coordinate)
  (hcoordinatePositive : ∀ a, betaRoot.IsPos a ↔
    E8A4RestrictedPositiveSupportR58.Positive (coordinate (Qroot.root a)))
  (hcoverage : ∀ x, E8A4RestrictedPositiveSupportR58.Positive x →
    ∃ a, coordinate (Qroot.root a) = x)
  (hnatural : ∀ a, coordinate (P.root a) =
    (TypeA4LatticeRationalFormR20.center (rootStar a).val.1,
      TypeA4LatticeRationalFormR20.center (rootStar a).val.2))
  (hpairing : ∀ a a', P.pairing a a' =
    TypeA4PairGlueFormR20.pairForm (rootStar a).val (rootStar a').val)
  (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
    (TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).1),
      TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).2)))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (f : ℕ) (horder : orderOf F.phi = f) (hweyl : u ^ f = 1)
  (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
  (hlam : orderOf lam = 5)
    [hLowerNormal : ((CyclicLiftGeometryR14.lower F.phi (C.levi (∅ : Finset I))).subgroupOf
      (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u))).Normal]
    [hRadicalNormal : ((C.radical b (∅ : Finset I)).subgroupOf (C.parabolic b (∅ : Finset I))).Normal]
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB f horder hweyl)
    (T : Finset (X ⧸ C.rootSpan (∅ : Finset I)))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan (∅ : Finset I))))
    (hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam),
      NonnegativeCombination T q)
    (A0 : T → Representation.IntertwiningMap
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam)))
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam))))
    (param : T → ℚ)
    (hA : ∀ i : T,
      A0 i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b (∅ : Finset I))
        (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam))
        (C.representative (chosenWeyl C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi))
          (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) i (hTall i i.property))) ∧
      A0 i ≠ 0 ∧ 1 < param i ∧
      (A0 i).toLinearMap * (A0 i).toLinearMap =
        ((param i : ℂ) - 1) • (A0 i).toLinearMap +
          (param i : ℂ) • (1 : Module.End ℂ
            (Representation.coindV (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam)))) ∧
      LinearIndependent ℂ ![(A0 i).toLinearMap, 1])
    (hodd : ∀ i j : T, ¬Even ((matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) i j) → param i = param j)
    (Q : (Module.End ℂ (standardInducedSpace C (standardGeometry C (original_geometry C hstruct hroot hlevi)) (∅ : Finset I) (Finset.empty_subset b.support) (linearCharacterRepresentation lam)))ˣ) (tau : Equiv.Perm ↥T)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C ((And.left (And.right (And.right (And.right (And.right hstruct))))))
      (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) Xi hext W.extension.z)
    (haction : ∀ i : T,
      (∃ c : ℚ, 0 < c ∧ relativeEquiv C (∅ : Finset I) u hu (i : X ⧸ C.rootSpan (∅ : Finset I)) =
        c • (tau i : X ⧸ C.rootSpan (∅ : Finset I))) ∧
      Q.val.comp ((A0 i).toLinearMap.comp Q.inv) = (A0 (tau i)).toLinearMap ∧
      param i = param (tau i))
    (hM : ∀ i j, (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) (tau i) (tau j) = (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) i j)
    (hpar : ∀ i, param (tau i) = param i)
    (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)) (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin)
      (fun i : T => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB))]
        Representation.IntertwiningMap ((Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))) ((Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))))
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)) (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin)
        (fun j : T => (param j : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2)
    (chi : Irr G)
    (fEta : Representation.IntertwiningMap chi.realization.representation
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype
        (MonoidHom.comp (linearCharacterRepresentation lam)
          (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi)
            b (∅ : Finset I) (Finset.empty_subset b.support))))))
    (hfEta : fEta ≠ 0)
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi (∅ : Finset I) < ⊤) : Prop :=
    ∃ pairData : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
      ((CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)).comap
        (CyclicSquareAmbientR19.inclusion F.phi))
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv (F.phi ^ 2)).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal (F.phi ^ 2))),
      pairData.alpha.field = characterField (Representation.character (linearCharacterRepresentation lam))

end InverseInstances

run_cmd do
  liftTermElabM do
    let target := `Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family
    let info ← getConstInfo target
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "Original matched export must be an ordinary proof-valued definition"
    let some value := info.value? (allowOpaque := true) | throwError "Missing matched VALUE"
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial matched export"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean matched TYPE/VALUE"
    unless (← isProp info.type) do throwError "Matched TYPE is not Prop"
    logInfo m!"FEIT_SELECTED_FLAGS typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_SELECTED_LEVELS {info.levelParams}"
    logInfo m!"FEIT_SELECTED_TYPE {info.type}"
    withOptions (fun o => o.setBool `pp.proofs true) do
      logInfo m!"FEIT_SELECTED_BODY {value}"
    logInfo m!"FEIT_SELECTED_AXIOMS {← Lean.collectAxioms target}"

feit_assert_module_axioms Feit.E8OriginalSameReturnMatchedR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family
feit_report_type Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family
    let expectedInfo ← getConstInfo ``expectedResult
    let some expectedValue := expectedInfo.value? (allowOpaque := true)
      | throwError "Missing independently reconstructed result"
    for e in #[expectedInfo.type,expectedValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean independent expected contract"
    unless info.levelParams.length == 4 && expectedInfo.levelParams.length == 4 do
      throwError "Expected four independent original domain universes; ordinary constituents Type0"
    let semanticActual ← forallTelescope info.type fun xs _ => do
      unless xs.size == 97 do throwError "Original matched domain count differs from97"
      let mut levels : Array Name := #[]
      for name in #[`I,`X,`Y,`k] do
        let mut found : Array Name := #[]
        for x in xs do
          let d ← getFVarLocalDecl x
          if d.userName == name then
            match d.type with
            | .sort (.succ (.param n)) => found := found.push n
            | _ => throwError "Original universe domain is not an independent Type parameter"
        unless found.size == 1 do throwError "Missing or duplicate universe domain"
        levels := levels.push found[0]!
      pure levels
    let expectedNames : Array Name := #[`uI,`uX,`uY,`uk]
    let mut used : Array Name := #[]
    for n in semanticActual do
      unless info.levelParams.contains n && !used.contains n do
        throwError "Original universe map is not a bijection"
      used := used.push n
    let mut levelArguments : List Level := []
    for n in expectedInfo.levelParams do
      let mut found : Array Name := #[]
      for i in [:expectedNames.size] do
        if expectedNames[i]! == n then found := found.push semanticActual[i]!
      unless found.size == 1 do throwError "Unexpected independent expected universe"
      levelArguments := levelArguments ++ [.param found[0]!]
    let expectedConstant := mkConst ``expectedResult levelArguments
    let expectedType ← inferType expectedConstant
    forallTelescope expectedType fun xs _ => do
      unless xs.size == 97 do throwError "Independent expected input count differs from97"
      let expected ← mkForallFVars xs (mkAppN expectedConstant xs)
      unless (← isDefEq info.type expected) do throwError "Complete original matched-pair TYPE differs"
      let expected ← instantiateMVars expected
      let actual ← instantiateMVars info.type
      unless (← isProp expected) do throwError "Expected matched contract is not Prop"
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-conversion complete TYPE"
      logInfo m!"FEIT_COMPLETE_TYPE_PASS domains=97 rigidUniverseBijection={semanticActual} expected={expectedNames} ordinaryConstituentLevel=0"
    forallTelescope info.type fun xs conclusion => do
      let payload : Array Name := #[`W,`T,`hTall,`hlin,`hrays,`hgen,`A0,`param,`hA,`hodd,`Q,`tau,`hQ,`haction,`hM,`hpar,`Psi,`hPsi]
      let mut names : Array Name := #[]
      for x in xs do
        let d ← getFVarLocalDecl x
        names := names.push d.userName
        if #[`hTensor,`hSquare,`hCommon,`hCommonReturn,`hselected,`hOrdinary,`hMatched,`hReturns,`hactual,`hConclusion].contains d.userName then
          throwError "Unexpected outcome input"
        logInfo m!"FEIT_ORIGINAL_DOMAIN {names.size-1} {d.userName} {repr d.binderInfo}: {d.type}"
      for i in [:18] do
        unless names[73+i]! == payload[i]! do throwError "Ordered original18 payload differs"
      let extras : Array Name := #[`chi,`fEta,`hfEta,`houter,`hcenter,`hproper]
      for i in [:6] do
        unless names[91+i]! == extras[i]! do throwError "Ordered existing six C inputs differ"
      logInfo m!"FEIT_ORIGINAL_RESULT {conclusion}"
      logInfo m!"FEIT_ORIGINAL_PAYLOAD_PASS total=97 payload=18 names={payload}"

run_cmd do
  liftTermElabM do
    let matched := Lean.mkPrivateNameCore `Feit.E8FiveOriginalSquareMatchedR54
      `Feit.E8FiveOriginalSquareMatchedR54.square_pair_from_ordinary_range
    let ordinary := `Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family
    for target in #[matched,ordinary] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean cached provider"
      unless (← isProp info.type) do throwError "Cached provider is not a proposition"
      let axioms ← Lean.collectAxioms target
      for a in axioms do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Nonstandard cached axiom"
      logInfo m!"FEIT_CACHED_FLAGS {target} all10False=true safe=true partial=false"
      logInfo m!"FEIT_CACHED_TYPE {target}: {info.type}"
      logInfo m!"FEIT_CACHED_LEVELS {target}: {info.levelParams}"
      logInfo m!"FEIT_CACHED_AXIOMS {target}: {axioms}"
    let matchedInfo ← getConstInfo matched
    let matchedNames ← forallTelescope matchedInfo.type fun xs _ => xs.mapM fun x => do
      pure (← getFVarLocalDecl x).userName
    let ordinaryArity ← forallTelescope (← getConstInfo ordinary).type fun xs _ => pure xs.size
    unless ordinaryArity == 91 do throwError "Cached original ordinary arity changed"
    let indexOf (name : Name) : MetaM Nat := do
      let mut found : Array Nat := #[]
      for i in [:matchedNames.size] do
        if matchedNames[i]! == name then found := found.push i
      unless found.size == 1 do throwError "Missing/duplicate cached matched binder {name}"
      pure found[0]!
    let some stored := (← getConstInfo `Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family).value? (allowOpaque := true)
      | throwError "Missing stored matched VALUE"
    lambdaTelescope stored fun originals body => do
      unless originals.size == 97 do throwError "Stored original binder count differs from97"
      for i in [:6] do
        let names : Array Name := #[`chi,`fEta,`hfEta,`houter,`hcenter,`hproper]
        unless (← getFVarLocalDecl originals[91+i]!).userName == names[i]! do
          throwError "Stored six original input order differs"
      let mut pending := [body]
      let mut visited : Std.HashSet ExprStructEq := {}
      let mut foundOrdinary := false
      let mut foundMatched := false
      let mut count : Nat := 0
      for _ in [:65536] do
        if foundOrdinary && foundMatched then break
        match pending with
        | [] => break
        | e :: rest =>
          pending := rest
          count := count + 1
          let key : ExprStructEq := ⟨e⟩
          if visited.contains key then continue
          visited := visited.insert key
          if e.isAppOfArity ordinary ordinaryArity then
            let args := e.getAppArgs
            for i in [:91] do
              if args[i]!.hasLooseBVars || args[i]!.hasMVar then
                throwError "Ordinary argument is not in the opened original context"
              unless (← isDefEq args[i]! originals[i]!) do
                throwError "Ordinary application changed original input {i}"
            foundOrdinary := true
            logInfo m!"FEIT_SAME_ORDINARY_APPLICATION {e}"
          if e.isAppOfArity matched matchedNames.size then
            let args := e.getAppArgs
            let selected : Array (Name × Nat) := #[(`eta,91),(`houter,94),(`hcenter,95),(`hproper,96)]
            for (providerName,originalIndex) in selected do
              let arg := args[← indexOf providerName]!
              if arg.hasLooseBVars || arg.hasMVar then
                throwError "Selected matched argument is not in the original context"
              unless (← isDefEq arg originals[originalIndex]!) do
                throwError "Matched application changed selected original slot {providerName}"
              logInfo m!"FEIT_MATCHED_ORIGINAL_SLOT {providerName} index={originalIndex} value={arg}"
            match e.getAppFn with
            | .const _ actualLevels =>
              unless actualLevels.length == matchedInfo.levelParams.length do
                throwError "Matched universe arity differs"
              let mut countLevel : Nat := 0
              for i in [:matchedInfo.levelParams.length] do
                if matchedInfo.levelParams[i]! == `uSquare then
                  unless actualLevels[i]!.normalize.isZero do
                    throwError "Matched constituent provider not specialized to Type0"
                  countLevel := countLevel + 1
              unless countLevel == 1 do throwError "Missing unique matched constituent universe"
              logInfo m!"FEIT_MATCHED_CONSTITUENT_TYPE0_PASS actualLevels={actualLevels}"
            | _ => throwError "Matched application is not a constant"
            foundMatched := true
          -- VALUE-only traversal: annotations are deliberately not provider evidence.
          -- Inner binder terms stay raw; no inferType/defeq is used on their loose slots.
          match e with
          | .app f a => pending := f :: a :: pending
          | .lam _ _ b _ => pending := b :: pending
          | .letE _ _ v b _ => pending := v :: b :: pending
          | .mdata _ b | .proj _ _ b => pending := b :: pending
          | _ => pure ()
      unless foundOrdinary && foundMatched do
        throwError "Required complete provider applications absent or capped; ordinary={foundOrdinary} matched={foundMatched} count={count} pending={pending.length}"
      logInfo m!"FEIT_APPLICATION_PASS ordinaryArity=91 sameOriginalInputs=91 samePayload=18 matchedArity={matchedNames.size} matchedOriginalSlots=4 rawPops={count} cap=65536 valueOnly=true noImportedBodyExpansion=true"

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.E8OriginalSameReturnMatchedR69 | throwError "Missing matched module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing matched inventory"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing mandatory inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE"
    logInfo m!"FEIT_INVENTORY {target} all10False=true safe=true partial=false"
  logInfo m!"FEIT_UNFILTERED_INVENTORY count={data.constNames.size}"

end Feit.Resume69E8OriginalSameReturnMatchedOwnR69
