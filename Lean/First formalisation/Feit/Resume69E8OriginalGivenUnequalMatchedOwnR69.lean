import Feit.AxiomGate
import Feit.E8OriginalGivenUnequalMatchedR69

/-! Fresh C GIVEN audit consuming the cached same-return matched provider.
The full119-domain original public contract remains unchanged. A separate
explicit97-domain D contract with rigid original universes is reconstructed
from its accepted independent quote. The raw private application checks SAME18,
the six existing C inputs and all46 explicitly named original arguments.
The private VALUE check follows the witnessed payload continuation path;
it is not a whole-private-VALUE traversal. Its extraction and scan share65536
charges. The public65536-charge check now follows the observed elimination,
selected-let and final actor paths, not every proof argument. The swap provider
is the literal function supplied to hgen, one final pair argument unapplied.
No imported bodies or type annotations are expanded. Model/hfull limits remain. -/
noncomputable section
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.Resume69E8GivenCachedMatchedContract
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
      logInfo m!"FEIT_CACHED_MATCHED_COMPLETE_TYPE_PASS domains=97 rigidUniverseBijection={semanticActual} expected={expectedNames} ordinaryConstituentLevel=0"

end Feit.Resume69E8GivenCachedMatchedContract

run_cmd do
  liftTermElabM do
    let selected := #[
      `Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched,
      Lean.mkPrivateNameCore `Feit.E8OriginalGivenUnequalMatchedR69
        `Feit.E8OriginalGivenUnequalMatchedR69.matched_from_original_unequal_return]
    for declaration in selected do
      let info ← getConstInfo declaration
      unless (match info with | .thmInfo _ => true | _ => false) do
        throwError "Selected consumer must be an ordinary theorem {declaration}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial selected consumer"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing selected original unequal VALUE"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean selected original TYPE/VALUE"
      unless (← isProp info.type) do throwError "Selected consumer is not a proposition"
      let dependencies ← Lean.collectAxioms declaration
      for dependency in dependencies do
        unless #[``propext,``Classical.choice,``Quot.sound].contains dependency do
          throwError "Nonstandard selected axiom {dependency}"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      withOptions (fun o => (o.setBool `pp.explicit false).setBool `pp.proofs true) do
        logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
        logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"

feit_assert_module_axioms Feit.E8OriginalGivenUnequalMatchedR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
feit_report_type Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
#print Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched

-- Whole expected contract comes from the accepted original equal branch.
-- The fixedness proof is checked not to occur in any subsequent domain/result.
run_cmd do
  liftTermElabM do
    let original := `Feit.E8OriginalGivenPrincipalMatchedR58.exists_original_given_principal_matched
    let actualName := `Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
    let originalInfo ← getConstInfo original
    let actualInfo ← getConstInfo actualName
    let originalConstant ← mkConstWithFreshMVarLevels original
    let originalType ← inferType originalConstant
    let rec replaceBranch (fuel : Nat) (expr : Expr) : MetaM (Expr × Nat) := do
      match fuel with
      | 0 => throwError "Original contract exceeds128 raw forall nodes"
      | fuel+1 =>
        match expr with
        | .forallE name domain body binderInfo =>
          let (newBody, count) ← replaceBranch fuel body
          if name == `hchiFixed then
            unless domain.isForall do throwError "Original fixedness is not literal forall"
            if body.hasLooseBVar 0 then
              throwError "Original fixedness proof occurs in a later domain/result"
            pure (.forallE `hchiMoved (mkApp (mkConst ``Not) domain) newBody binderInfo, count+1)
          else pure (.forallE name domain newBody binderInfo, count)
        | _ => pure (expr,0)
    let (expected, edits) ← replaceBranch 128 originalType
    unless edits == 1 do throwError "Expected exactly one original fixedness binder"
    unless originalInfo.levelParams.length == actualInfo.levelParams.length do
      throwError "Original universe-parameter counts differ"
    unless (← isDefEq actualInfo.type expected) do
      throwError "Full119-domain contract differs beyond the prescribed moved branch"
    let expected ← instantiateMVars expected
    let originalConstant ← instantiateMVars originalConstant
    let actualType ← instantiateMVars actualInfo.type
    for e in #[expected,originalConstant,actualType] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Post-comparison original contract is not closed and clean"
    unless (← isProp expected) do throwError "Expected contract is not Prop"
    let .const originalHead levels := originalConstant
      | throwError "Resolved original contract constant shape changed"
    unless originalHead == original do throwError "Original contract constant changed"
    let mut resolved : Array Name := #[]
    for level in levels do
      let .param name := level | throwError "Original universe did not resolve to one actual parameter"
      if resolved.contains name || !actualInfo.levelParams.contains name then
        throwError "Original universe map is not injective into actual parameters"
      resolved := resolved.push name
    unless resolved.size == actualInfo.levelParams.length &&
        actualInfo.levelParams.all (fun name => resolved.contains name) do
      throwError "Original universe map is not a bijection"
    logInfo m!"FEIT_FULL_ORIGINAL_CONTRACT_PASS edits={edits} originalLevels={originalInfo.levelParams} actualLevels={actualInfo.levelParams} resolvedOriginalLevels={resolved} fullDependentType=true originalProofIndependent=true"

run_cmd do
  liftTermElabM do
    let declaration := `Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 119 do
        throwError "Original unequal public count changed: {hypotheses.size}"
      let named ← hypotheses.mapM fun hypothesis => do
        let localDecl ← hypothesis.fvarId!.getDecl
        pure (localDecl.userName, hypothesis)
      withOptions (fun o => o.setBool `pp.explicit false) do
        for hypothesis in hypotheses do
          let localDecl ← hypothesis.fvarId!.getDecl
          logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis}: {localDecl.type}"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"
      let find (name : Name) : MetaM Expr := do
        let some item := named.find? (fun item => item.1 == name)
          | throwError "Missing original public input {name}"
        pure item.2
      for name in #[`G, `C, `hstruct, `hroot, `hlevi, `F, `u, `hu, `lam,
          `hB, `hBasis, `hAbsolute, `partitions, `hfull, `chi, `hchi,
          `hchiMoved, `pi, `hpi, `hline, `hPhi, `hN, `hinput,
          `hcoordinatePositive, `hcoverage, `hnatural, `hpairing,
          `hrootAction, `houter, `hcenter, `hproper] do
        discard <| find name
      unless !(named.any (fun item => item.1 == `hchiFixed)) do
        throwError "Fixed branch was retained instead of moved branch"
      let movedType ← inferType (← find `hchiMoved)
      unless movedType.isAppOfArity ``Not 1 && movedType.getAppArgs[0]!.isForall do
        throwError "Expected literal negated universal fixedness branch"
      let fullType ← inferType (← find `hfull)
      unless fullType.isAppOf ``Function.Surjective do
        throwError "Original full-action source domain changed"
      let chi ← find `chi
      let realization ← mkAppM ``Feit.Irr.realization #[chi]
      let actor ← mkAppM ``Feit.CyclicAutomorphismAmbient.characterStabilizer #[chi]
      let matched ← mkAppM ``Feit.CyclotomicMatchedPairRealization
        #[← find `G, realization, actor]
      let expected ← mkAppM ``Nonempty #[matched]
      unless ← isDefEq conclusion expected do
        throwError "Conclusion is not matched realization of GIVEN chi and full stabilizer"
      let expected ← instantiateMVars expected
      let conclusion ← instantiateMVars conclusion
      if expected.hasSorry || expected.hasSyntheticSorry || expected.hasMVar ||
          conclusion.hasSorry || conclusion.hasSyntheticSorry || conclusion.hasMVar then
        throwError "Unresolved reconstructed GIVEN-character result"
      logInfo "FEIT_EXACT_GIVEN_CHI_FULL_ACTOR_RESULT true publicBinders=119"

run_cmd do
  liftTermElabM do
    let declaration := Lean.mkPrivateNameCore `Feit.E8OriginalGivenUnequalMatchedR69
      `Feit.E8OriginalGivenUnequalMatchedR69.matched_from_original_unequal_return
    let info ← getConstInfo declaration
    let rec visit (fuel : Nat) (expr : Expr) (count lets : Nat) : MetaM Unit := do
      if count + lets > 192 then throwError "Private original consumer telescope exceeded bound"
      match fuel with
      | 0 => throwError "Private original consumer telescope fuel exhausted"
      | fuel + 1 =>
        match expr with
        | .forallE name domain body binderInfo =>
          logInfo m!"FEIT_PRIVATE_DOMAIN {count} {name}: {domain}"
          withLocalDecl name binderInfo domain fun x => visit fuel (body.instantiate1 x) (count+1) lets
        | .letE name domain value body _ =>
          logInfo m!"FEIT_PRIVATE_CONTEXT {lets} {name}: {domain} := {value}"
          withLetDecl name domain value fun x => visit fuel (body.instantiate1 x) count (lets+1)
        | _ =>
          unless expr.isAppOfArity ``Exists 2 do
            throwError "Expected original square matched-pair existential"
          logInfo m!"FEIT_PRIVATE_RESULT {expr}"
          logInfo m!"FEIT_PRIVATE_COUNTS binders={count} lets={lets}"
    withOptions (fun o => o.setBool `pp.explicit false) do visit 193 info.type 0 0

run_cmd do
  let providers := #[
    `Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family,
    Lean.mkPrivateNameCore `Feit.E8FiveOriginalSquareActorR54
      `Feit.E8FiveOriginalSquareActorR54.square_full_actor,
    `Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload]
  for declaration in providers do
    let info ← getConstInfo declaration
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing cached original provider VALUE {declaration}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean cached original provider {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    for dependency in dependencies do
      unless #[``propext,``Classical.choice,``Quot.sound].contains dependency do
        throwError "Nonstandard cached provider axiom {dependency}"
    logInfo m!"FEIT_CACHED_PROVIDER {declaration}: {info.type}"
    logInfo m!"FEIT_CACHED_PROVIDER_LEVELS {declaration}: {info.levelParams}"
    logInfo m!"FEIT_CACHED_PROVIDER_AXIOMS {declaration}: {dependencies}"
    logInfo m!"FEIT_CACHED_PROVIDER_FLAGS {declaration} allTenFalse=true safe=true partial=false"


-- The private raw VALUE uses the observed80-lambda/one-hirr-let/payload39/
-- final18-lambda/directD path. This is narrower provenance, not a complete
-- private VALUE traversal. All extraction charges use its existing65536 cap.
-- The private70 SAME-argument checks remain unchanged. Public provenance uses
-- only the witnessed elimination/selected-let/constructor paths below.
run_cmd do
  liftTermElabM do
    let privateConsumer := Lean.mkPrivateNameCore `Feit.E8OriginalGivenUnequalMatchedR69
      `Feit.E8OriginalGivenUnequalMatchedR69.matched_from_original_unequal_return
    let matched := `Feit.E8OriginalSameReturnMatchedR69.original_matched_from_ordinary_family
    let actor := Lean.mkPrivateNameCore `Feit.E8FiveOriginalSquareActorR54
      `Feit.E8FiveOriginalSquareActorR54.square_full_actor
    let payload : Array Name := #[`W,`T,`hTall,`hlin,`hrays,`hgen,`A0,`param,`hA,`hodd,`Q,`tau,`hQ,`haction,`hM,`hpar,`Psi,`hPsi]
    let matchedNames ← forallTelescope (← getConstInfo matched).type fun xs _ =>
      xs.mapM fun x => return (← getFVarLocalDecl x).userName
    unless matchedNames.size == 97 do throwError "Cached matched arity differs from97"
    for i in [:18] do
      unless matchedNames[73+i]! == payload[i]! do throwError "Cached matched payload positions differ"
    let extras : Array Name := #[`chi,`fEta,`hfEta,`houter,`hcenter,`hproper]
    for i in [:6] do
      unless matchedNames[91+i]! == extras[i]! do throwError "Cached matched six original inputs differ"
    let namedOriginal : Array Name := #[`C,`hstruct,`hroot,`hlevi,`hproduct,`htwo,`hunramified,`hequal,`hG1,`hG2,`F,`u,`hu,`lam,`hB,`hBasis,`hAbsolute,`Kalg,`Dstar,`L,`coordinates,`sD,`rootStar,`rootCoroot,`dualAction,`hinput,`hpointOrder,`Qroot,`betaRoot,`hQroot,`hrootPositive,`coordinate,`hinj,`hcoordinatePositive,`hcoverage,`hnatural,`hpairing,`hrootAction,`Xi,`hext,`f,`horder,`hweyl,`hpfield,`hfour,`hlam,`chi,`fEta,`hfEta,`houter,`hcenter,`hproper]
    let mut checkedSlots : Array (Name × Nat) := #[]
    for name in namedOriginal ++ payload do
      let mut found : Array Nat := #[]
      for i in [:matchedNames.size] do
        if matchedNames[i]! == name then found := found.push i
      unless found.size == 1 do throwError "Missing/duplicate matched original binder {name}"
      checkedSlots := checkedSlots.push (name,found[0]!)
    unless checkedSlots.size == 70 do throwError "Expected46 named originals plus six inputs plus18 payload"
    for (target, providers) in #[
        (privateConsumer, #[matched,
          `Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload]),
        (`Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched,
          #[privateConsumer,actor,
            `Feit.E8OriginalCanonicalPrincipalFamilyR57.original_given_principal,
            `Feit.E8OriginalCanonicalGeneratorR57.original_generator_fixed_iff,
            `Feit.E8OriginalCanonicalGeneratorR57.original_generator_swap,
            `Feit.E8FiveOriginalPrincipalPeriodR55.original_principal_period_data,
            `Feit.E8FiveOriginalTorusLowerR55.exists_original_torus_lower_extension,
            `Feit.CarterOriginalCoefficientRealizationR18.exists_original_coefficient_realization])] do
      let specs ← providers.mapM fun provider => do
        let info ← getConstInfo provider
        let arity ← forallTelescope info.type fun xs _ => pure xs.size
        pure (provider,arity)
      let some value := (← getConstInfo target).value? (allowOpaque := true)
        | throwError "Missing provider-scan VALUE"
      let mut pending : List (Expr × Array (Name × Bool)) := [(value,#[])]
      let mut seen : Array Name := #[]
      let mut count : Nat := 0
      let mut matchedCalls : Nat := 0
      if target == privateConsumer then
        let payloadProvider := `Feit.E8OriginalGivenPrincipalMatchedR58.with_original_return_payload
        let mut current := value
        let mut context : Array (Name × Bool) := #[]
        let mut lambdaCount : Nat := 0
        let mut letCount : Nat := 0
        for _ in [:256] do
          count := count+1
          match current with
          | .lam name _ body _ =>
            unless lambdaCount < 80 && letCount == 0 do
              throwError "Private outer lambda placement changed"
            context := context.push (name,false)
            lambdaCount := lambdaCount+1
            current := body
          | .letE name _ _ body _ =>
            unless lambdaCount == 80 && letCount == 0 && name == `hirr do
              throwError "Private observed hirr let placement changed"
            context := context.push (name,true)
            letCount := letCount+1
            current := body
          | .mdata _ body => current := body
          | _ => break
        unless lambdaCount == 80 && letCount == 1 && context.size == 81 do
          throwError "Private observed outer80/one-let context changed"
        let mut payloadHead := current
        let mut reversedArgs : Array Expr := #[]
        for _ in [:80] do
          count := count+1
          match payloadHead with
          | .app fn arg =>
            reversedArgs := reversedArgs.push arg
            payloadHead := fn
          | .mdata _ body => payloadHead := body
          | _ => break
        unless payloadHead.isConstOf payloadProvider && reversedArgs.size == 39 do
          throwError "Expected exact saturated payload39 application"
        unless specs.any (fun spec => spec.1 == payloadProvider && spec.2 == 39) do
          throwError "Cached payload arity differs from39"
        -- Application peeling visits the final argument first: raw slot38.
        current := reversedArgs[0]!
        let mut continuationCount : Nat := 0
        for _ in [:64] do
          count := count+1
          match current with
          | .lam name _ body _ =>
            unless continuationCount < 18 && name == payload[continuationCount]! do
              throwError "Private ordered18 continuation changed"
            context := context.push (name,false)
            continuationCount := continuationCount+1
            current := body
          | .mdata _ body => current := body
          | _ => break
        unless continuationCount == 18 && context.size == 99 do
          throwError "Private continuation context must retain80+hirr+18"
        let mut matchedHead := current
        let mut matchedArity : Nat := 0
        for _ in [:196] do
          count := count+1
          match matchedHead with
          | .app fn _ =>
            matchedArity := matchedArity+1
            matchedHead := fn
          | .mdata _ body => matchedHead := body
          | _ => break
        unless matchedHead.isConstOf matched && matchedArity == 97 do
          throwError "Private payload continuation is not direct matched97"
        unless count < 65536 do throwError "Private extraction exhausted existing scan budget"
        seen := #[payloadProvider]
        pending := [(current,context)]
        logInfo m!"FEIT_PRIVATE_CONTINUATION_PATH outerLambdas=80 lets=1 letName=hirr payloadArity=39 finalSlot=38 continuationLambdas=18 matchedArity=97 rawBinderDepth=99 extractionCharges={count} sharedCap=65536 wholePrivateTraversal=false"
      else
        let swap := `Feit.E8OriginalCanonicalGeneratorR57.original_generator_swap
        let fixed := `Feit.E8OriginalCanonicalGeneratorR57.original_generator_fixed_iff
        let covariance := `Feit.E8OriginalGivenPrincipalMatchedR58.ambient_family_covariance
        let swapInfo ← getConstInfo swap
        let swapLast ← forallTelescope swapInfo.type fun xs _ => do
          unless xs.size > 0 do throwError "Swap provider has no final pair"
          pure (← getFVarLocalDecl xs[xs.size-1]!).userName
        unless swapLast == `pair do throwError "Swap final binder must be pair"
        let covarianceArity ← forallTelescope (← getConstInfo covariance).type fun xs _ => pure xs.size
        unless covarianceArity == 11 do throwError "Covariance8 parameters plus3 result domains changed"
        let constructorInfo ← getConstInfo ``Feit.CyclotomicMatchedPairRealization.mk
        let constructorShape ← forallTelescope constructorInfo.type fun xs _ => do
          unless xs.size > 0 do throwError "Missing matched constructor fields"
          pure (xs.size,(← getFVarLocalDecl xs[xs.size-1]!).userName)
        unless constructorShape == (14,`action_image) do
          throwError "Matched constructor14/final action_image changed"
        let peel (fuel : Nat) (e : Expr) : MetaM (Expr × Array Expr × Nat) := do
          let mut head := e
          let mut reversed : Array Expr := #[]
          let mut used : Nat := 0
          for _ in [:min 256 fuel] do
            used := used+1
            match head with
            | .app fn arg =>
              reversed := reversed.push arg
              head := fn
            | .mdata _ body => head := body
            | _ => break
          if head.isApp || head.isMData then throwError "Public application peeling exhausted shared budget"
          pure (head,reversed,used)
        let mut current := value
        let mut context : Array (Name × Bool) := #[]
        let mut outer : Nat := 0
        for _ in [:256] do
          count := count+1
          match current with
          | .lam name _ body _ =>
            outer := outer+1
            context := context.push (name,false)
            current := body
          | .mdata _ body => current := body
          | _ => break
        unless outer == 119 && context.size == 119 do
          throwError "Public observed119 outer lambdas changed"
        -- Tags:0 elimination spine,1 hne,2 covariance,3 hfixed,4 swap function.
        let mut spine : List (Expr × Array (Name × Bool) × Nat) := [(current,context,0)]
        let mut selectedLets : Array Name := #[]
        for _ in [:65536-count] do
          match spine with
          | [] => break
          | (e,ctx,tag) :: rest =>
            if count >= 65536 then throwError "Public path exhausted existing65536 budget"
            spine := rest
            count := count+1
            if ctx.size > 256 then throwError "Public path binder stack exceeds256"
            match e with
            | .lam name _ body _ =>
              unless tag == 0 || (tag == 1 && name == `hequalLabels) do
                throwError "Unexpected public selected-path lambda"
              spine := (body,ctx.push (name,false),tag) :: spine
            | .letE name _ val body _ =>
              if tag == 1 then
                unless name == `hfixed do throwError "hne must expose the observed hfixed let"
                unless !selectedLets.contains name do throwError "Duplicate selected hfixed"
                selectedLets := selectedLets.push name
                spine := (val,ctx,3) :: spine
              else
                unless tag == 0 do throwError "Unexpected selected-path let"
                spine := (body,ctx.push (name,true),0) :: spine
                if #[`hne,`hequivariant,`hreturn].contains name then
                  unless !selectedLets.contains name do throwError "Duplicate selected public let"
                  selectedLets := selectedLets.push name
                  let nextTag := if name == `hne then 1 else if name == `hequivariant then 2 else 0
                  spine := (val,ctx,nextTag) :: spine
            | .mdata _ body => spine := (body,ctx,tag) :: spine
            | .bvar _ => unless tag == 0 do throwError "Selected public value is only a binder"
            | _ =>
              let (head,args,used) ← peel (65536-count) e
              count := count+used
              if let .const provider _ := head then
                if let some spec := specs.find? (fun spec => spec.1 == provider) then
                  if provider == swap then
                    unless tag == 4 && args.size+1 == spec.2 do
                      throwError "Expected swap function with only final pair unapplied"
                  else
                    unless tag == 0 && args.size == spec.2 do
                      throwError "Required public provider is not the exact full application"
                  unless !seen.contains provider do throwError "Duplicate selected public provider path"
                  seen := seen.push provider
                  logInfo m!"FEIT_PUBLIC_PATH_PROVIDER {provider} suppliedArity={args.size} fullArity={spec.2} finalPairUnapplied={provider == swap} rawBinderDepth={ctx.size} charges={count}"
                  continue
              if tag == 1 then
                let .bvar index := head | throwError "hne must apply original hchiMoved"
                unless index < ctx.size && ctx[ctx.size-1-index]!.1 == `hchiMoved && args.size == 1 do
                  throwError "hne changed its original moved-character argument"
                spine := (args[0]!,ctx,1) :: spine
              else if tag == 2 then
                unless head.isConstOf covariance && args.size == 8 do
                  throwError "Expected covariance8 with final hgen function"
                spine := (args[0]!,ctx,4) :: spine
              else if tag == 3 then
                if head.isConstOf ``Iff.mpr then
                  unless args.size == 4 do throwError "Expected Iff.mpr4 in hfixed"
                  spine := (args[1]!,ctx,0) :: spine
                else
                  let .proj structName field proof := head
                    | throwError "Expected exact Iff.mpr projection in hfixed"
                  unless structName == ``Iff && field == 1 && args.size == 1 do
                    throwError "Expected Iff field1 applied to one equality proof"
                  spine := (proof,ctx,0) :: spine
              else
                unless tag == 0 do throwError "Missing exact selected swap provider"
                if head.isConstOf ``Exists.casesOn || head.isConstOf ``And.casesOn then
                  unless args.size == 5 do throwError "Expected exact five-argument eliminator"
                  spine := (args[1]!,ctx,0) :: (args[0]!,ctx,0) :: spine
                else if head.isConstOf ``Eq.ndrec then
                  unless args.size == 8 do throwError "Expected Eq.ndrec6 plus two original proof arguments"
                  spine := (args[4]!,ctx,0) :: spine
                else if head.isConstOf ``Nonempty.intro then
                  unless args.size == 2 do throwError "Expected Nonempty.intro2"
                  spine := (args[0]!,ctx,0) :: spine
                else if head.isConstOf ``Feit.CyclotomicMatchedPairRealization.mk then
                  unless args.size == 14 do throwError "Expected matched constructor14"
                  spine := (args[0]!,ctx,0) :: spine
                else
                  throwError "Unexpected public proof-spine head: {head}"
        unless spine.isEmpty do throwError "Public path exceeds existing65536 budget"
        unless selectedLets.size == 4 && #[`hne,`hfixed,`hequivariant,`hreturn].all selectedLets.contains do
          throwError "Missing exact selected public let paths"
        pending := []
        logInfo m!"FEIT_PUBLIC_PATH_PASS selectedLets={selectedLets} required={providers.size} charges={count} cap=65536 wholePublicTraversal=false allEightProvidersRequired=true"
      for _ in [:65536-count] do
        match pending with
        | [] => break
        | (expr,context) :: rest =>
          pending := rest
          count := count+1
          if context.size > 256 then throwError "Raw provider binder stack exceeds256"
          if let .const head _ := expr.getAppFn then
            if let some spec := specs.find? (fun spec => spec.1 == head) then
              let args := expr.getAppArgs
              if args.size == spec.2 then
                if head == matched then
                  unless args.size == 97 do throwError "Matched provider arity differs from97"
                  for (name,slot) in checkedSlots do
                    let .bvar index := args[slot]!.consumeMData
                      | throwError "Matched argument is not the original binder {name}"
                    unless index < context.size do throwError "Out-of-scope matched original binder"
                    let binding := context[context.size-1-index]!
                    unless binding.1 == name && !binding.2 do
                      throwError "Matched application changed original binder {name}"
                  matchedCalls := matchedCalls+1
                if !seen.contains head then
                  seen := seen.push head
                  logInfo m!"FEIT_VALUE_PROVIDER {target}: {head} fullArity={spec.2} rawBinderDepth={context.size}"
          match expr with
          | .app f a => pending := (f,context) :: (a,context) :: pending
          | .lam name _ body _ => pending := (body,context.push (name,false)) :: pending
          | .letE name _ value body _ =>
            pending := (value,context) :: (body,context.push (name,true)) :: pending
          | .mdata _ body | .proj _ _ body => pending := (body,context) :: pending
          | _ => pure ()
      unless pending.isEmpty do throwError "Raw provider VALUE scan exceeds65536 nodes"
      for provider in providers do
        unless seen.contains provider do throwError "Missing full cached provider application {target}:{provider}"
      if target == privateConsumer && matchedCalls == 0 then
        throwError "No SAME70-slot original matched application"
      logInfo m!"FEIT_VALUE_PROVIDERS_PASS {target} nodes={count} cap=65536 required={providers.size} matchedCalls={matchedCalls} matchedCheckedSlots=70 sameOrdered18=true sameSix=true noImportedBodyExpansion=true typeAnnotationsSkipped=true"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.E8OriginalGivenUnequalMatchedR69
  let some moduleIndex := env.getModuleIdx? moduleName
    | throwError "Missing original unequal inventory module"
  let some moduleData := env.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing original unequal module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing mandatory original inventory VALUE {declaration}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} kind={kind} allTenFalse=true safe=true partial=false"
  logInfo m!"FEIT_UNFILTERED_INVENTORY count={moduleData.constNames.size}"
