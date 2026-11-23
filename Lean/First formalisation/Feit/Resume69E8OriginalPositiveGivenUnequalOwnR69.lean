import Feit.AxiomGate
import Feit.E8OriginalPositiveGivenUnequalR69

/-! Fresh explicit original contract for the SAME prescribed E8 character.
All original domains are reconstructed from the reviewed source; no inferred
new TYPE is used as its own expected contract. Four semantic universes remain
rigid. The local degree helper is checked against its independent six-domain
statement. Positive provider checks follow the immediate hActor let and final
consumer application, not a whole proof graph or imported body expansion.
All owned stored TYPEs and VALUEs are printed and checked for ten placeholder
flags, safety/partiality and standard transitive axioms. -/
noncomputable section
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E8OriginalPositiveGivenUnequalOwnR69
universe uI uX uY uk
macro "actualFiniteDegreePos" : term => do
  let n := Lean.mkPrivateNameCore `Feit.E8OriginalPositiveGivenUnequalR69
    `Feit.E8OriginalPositiveGivenUnequalR69.finite_degree_pos
  pure (mkCIdent n)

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


private def expectedDegree (k : Type uk) [Field k] [Fintype k]
    (p f : ℕ) (hcard : Fintype.card k = p ^ f) : Prop := 0 < f

private def expected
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
  (hpositive : Set.MapsTo (relativeEquiv C (∅ : Finset I) u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)))

  (hwhole : ∀ w : D.W, pairStabilizes C (∅ : Finset I) (linearCharacterRepresentation lam) w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))






  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


  {H SC A : Type} [Group H] [Group SC] [Group A] [Fintype A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr SC)) (UA : Set (Irr A))
  (Jcanon : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionJordanStringsR3.PartitionOf 5)
  (q : SC →* H) (e : SC ≃* A × A)
  (hcover : ∀ (v : UH) (c : SC), (cover v).val c = v.val (q c))
  (hproductTrace : ∀ (v : UC) (c : SC), v.val c =
    (product v).1.val (e c).1 * (product v).2.val (e c).2)
  (beta : MulAut H) (gamma : MulAut SC) (a1 a2 : MulAut A)
  (hstable : ∀ v : E, Irr.automorphism F.phi v.val ∈ E)
  (hJ : ∀ (v : E) (h : H),
    (Jcanon ⟨Irr.automorphism F.phi v.val, hstable v⟩).val (beta h) = (Jcanon v).val h)
  (hq : ∀ c : SC, q (gamma c) = beta (q c))
  (hchart : ∀ c : SC, e (gamma c) = (a1 (e c).2, a2 (e c).1))
  (hfix1 : ∀ (v : UA) (x : A), v.val (a1 x) = v.val x)
  (hfix2 : ∀ (v : UA) (x : A), v.val (a2 x) = v.val x)
  (B : Subgroup A)
  (hprincipal : ∀ v : UA, characterInnerProduct (v.val : A → ℂ)
    (inducedCharacterFunction B (fun _ => (1 : ℂ))) ≠ 0)
  (chi : Irr G)



  (hHC : ∀ v : E,
    characterInnerProduct (v.val : G → ℂ)
      (inducedCharacterFunction (C.parabolic b (∅ : Finset I))
        (Representation.character (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset _)))))) =
    characterInnerProduct (fun x : A × A => (cover (Jcanon v)).val (e.symm x))
      (fun x : A × A => inducedCharacterFunction B (fun _ => (1 : ℂ)) x.1 *
        inducedCharacterFunction B (fun _ => (1 : ℂ)) x.2))


  (pi : Multiplicative TypeA4PairGlueLatticeR20.glued →* C.levi (∅ : Finset I))
  (hpi : Function.Surjective pi)
  {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : TypeA4PairGlueLatticeR20.glued,
    lam (pi (Multiplicative.ofAdd x)) = (TypeA4PairOrderFivePointR20.point hζ x).toMul)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hPhi : ∀ x : TypeA4PairGlueLatticeR20.glued,
    F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) = pi (Multiplicative.ofAdd (p • x)))
  (hN : ∀ x : TypeA4PairGlueLatticeR20.glued,
    CarterMovingLeviEquivR15.leviEquiv C
      (And.left (And.right (And.right (And.right (And.right hstruct)))))
      (hroot hstruct) u ∅ ∅ hu (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd
      ((TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
        E8FiveOriginalTorusLowerR55.positiveExponent p) x)))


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
    (hchi : chi ∈ E) (hchiMoved : ¬ ∀ g : G, chi (F.phi g) = chi g)
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (weylAction : D.W →* Equiv.Perm TypeA4PairGlueLatticeR20.glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u = TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
      E8FiveOriginalTorusLowerR55.positiveExponent p)
    (Kmodel : Type) [Field Kmodel] [IsAlgClosed Kmodel] [CharP Kmodel p]
    (Hmodel : Grp (Over (Spec (CommRingCat.of Kmodel)))) (FpModel : End Hmodel)
    (ikModel : k →+* Kmodel)
    (eModel : G ≃* EndomorphismFixedPeriodR11.fixed
      (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f)
    (xModel : I → Multiplicative Kmodel →*
      (AlgebraicSchemeActionR8.base Kmodel ⟶ Hmodel.X))
    (hpinModel : ∀ (a : I) (t : k),
      (eModel (pin.x a (Multiplicative.ofAdd t))).val =
        xModel a (Multiplicative.ofAdd (ikModel t)))
    (hpositiveModel : ∀ (a : I) (t : Kmodel),
      (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel)
          (xModel a (Multiplicative.ofAdd t)) = xModel a (Multiplicative.ofAdd (t ^ p)))
    (naturalModel : CyclicAutomorphismAmbient.Ambient
        (EndomorphismFixedPeriodR11.automorphism
          (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
          (actualFiniteDegreePos k p f hcard)) ≃*
      MulAut (EndomorphismFixedPeriodR11.fixed
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f))
    (hnormalModel : ∀ s : EndomorphismFixedPeriodR11.fixed
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f,
      naturalModel (SemidirectProduct.inl s) = MulAut.conj s)
    (hgeneratorModel : naturalModel
        (CyclicAutomorphismRepresentationR14.generatorElement
          (EndomorphismFixedPeriodR11.automorphism
            (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
            (actualFiniteDegreePos k p f hcard))) =
      EndomorphismFixedPeriodR11.automorphism
        (GroupSchemeFixedPointActionR8.pointEnd Kmodel FpModel) f
        (actualFiniteDegreePos k p f hcard)) : Prop :=
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      (CyclicAutomorphismAmbient.characterStabilizer chi))

run_cmd do
  liftTermElabM do
    let helper := Lean.mkPrivateNameCore `Feit.E8OriginalPositiveGivenUnequalR69
      `Feit.E8OriginalPositiveGivenUnequalR69.finite_degree_pos
    let hi ← getConstInfo helper
    unless (match hi with | .thmInfo _ => true | _ => false) do
      throwError "Degree helper must be a theorem"
    unless hi.levelParams.length == 1 do throwError "Degree helper must keep one universe"
    let degreeExpected ← getConstInfo ``expectedDegree
    unless degreeExpected.levelParams.length == 1 do throwError "Independent degree universe differs"
    let some degreeValue := degreeExpected.value? (allowOpaque := true)
      | throwError "Missing independent degree contract"
    for expr in #[degreeExpected.type,degreeValue] do
      if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
        throwError "Unclean independent degree contract"
    let degreeConstant := mkConst ``expectedDegree [Level.param hi.levelParams.head!]
    forallTelescope (← inferType degreeConstant) fun xs _ => do
      unless xs.size == 6 do throwError "Independent degree arity differs"
      let helperType ← mkForallFVars xs (mkAppN degreeConstant xs)
      unless ← isDefEq hi.type helperType do throwError "Independent degree helper contract differs"
    forallTelescope hi.type fun xs _ => do
      unless xs.size == 6 do throwError "Degree helper arity differs"
    logInfo m!"FEIT_POS_GIVEN_HELPER_TYPE {hi.type}"
    withOptions (fun o => o.setBool `pp.proofs true) do
      logInfo m!"FEIT_POS_GIVEN_HELPER_BODY {hi.value? (allowOpaque := true)}"
    let target := `Feit.E8OriginalPositiveGivenUnequalR69.exists_original_positive_given_unequal_principal_matched
    let info ← getConstInfo target
    unless (match info with | .thmInfo _ => true | _ => false) do
      throwError "Original adapter must be a theorem"
    let ei ← getConstInfo ``expected
    let some ev := ei.value? (allowOpaque := true) | throwError "Missing explicit expected contract"
    for expr in #[ei.type,ev] do
      if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
        throwError "Unclean independent expected contract"
    unless info.levelParams.length == 4 && ei.levelParams.length == 4 do
      throwError "Expected four independent original universes"
    let actualLevels ← forallTelescope info.type fun xs _ => do
      unless xs.size == 129 do throwError "Original adapter domain count differs from129"
      let mut out : Array Name := #[]
      for name in #[`I,`X,`Y,`k] do
        let mut found : Array Name := #[]
        for x in xs do
          let d ← getFVarLocalDecl x
          if d.userName == name then
            let .sort (.succ (.param level)) := d.type
              | throwError "Original universe not an independent Type parameter"
            found := found.push level
        unless found.size == 1 && info.levelParams.contains found[0]! &&
            !out.contains found[0]! do throwError "Original universe mapping not bijective"
        out := out.push found[0]!
      pure out
    let expectedNames : Array Name := #[`uI,`uX,`uY,`uk]
    let mut levels : List Level := []
    for level in ei.levelParams do
      let mut found : Array Name := #[]
      for i in [:expectedNames.size] do
        if level == expectedNames[i]! then found := found.push actualLevels[i]!
      unless found.size == 1 do throwError "Unexpected expected universe"
      levels := levels ++ [.param found[0]!]
    let ec := mkConst ``expected levels
    forallTelescope (← inferType ec) fun xs _ => do
      unless xs.size == 129 do throwError "Explicit expected telescope count differs"
      let contract ← mkForallFVars xs (mkAppN ec xs)
      unless ← isDefEq info.type contract do throwError "Whole original129 contract differs"
      for expr in #[← instantiateMVars info.type,← instantiateMVars contract] do
        if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
          throwError "Unclosed postcomparison contract"
        unless ← isProp expr do throwError "Original expected contract is not Prop"
    forallTelescope info.type fun xs result => do
      for i in [:xs.size] do
        let d ← getFVarLocalDecl xs[i]!
        if #[`hfull,`houter,`hcenter,`hproper,`hf,`hConclusion,`hActor,`hMatched].contains d.userName then
          throwError "Unexpected supplied actor/degree/outcome hypothesis"
        logInfo m!"FEIT_POS_GIVEN_DOMAIN {i} {d.userName} {repr d.binderInfo}: {d.type}"
      logInfo m!"FEIT_POS_GIVEN_RESULT {result}"
    logInfo m!"FEIT_POS_GIVEN_CONTRACT_PASS domains=129 rigidUniverses={actualLevels} helperDomains=6 degreeDerived=true"
    logInfo m!"FEIT_POS_GIVEN_TYPE {info.type}"
    withOptions (fun o => o.setBool `pp.proofs true) do
      logInfo m!"FEIT_POS_GIVEN_BODY {info.value? (allowOpaque := true)}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalPositiveGivenUnequalR69.exists_original_positive_given_unequal_principal_matched

run_cmd do
  liftTermElabM do
    let actor := `Feit.E8OriginalPositiveActorR69.original_actor_and_properness
    let consumer := `Feit.E8OriginalGivenUnequalMatchedR69.exists_original_given_unequal_principal_matched
    let helper := Lean.mkPrivateNameCore `Feit.E8OriginalPositiveGivenUnequalR69
      `Feit.E8OriginalPositiveGivenUnequalR69.finite_degree_pos
    for target in #[actor,consumer,helper] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing cached/helper VALUE"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached/helper declaration"
      for expr in #[info.type,value] do
        if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
          throwError "Unclean cached/helper TYPE/VALUE"
      unless ← isProp info.type do throwError "Cached/helper TYPE must be Prop"
      let axioms ← Lean.collectAxioms target
      for ax in axioms do
        unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
          throwError "Unexpected cached/helper axiom"
      logInfo m!"FEIT_POS_GIVEN_CACHED {target} tenFlagsFalse=true safe=true partial=false levels={info.levelParams} axioms={axioms}"
      logInfo m!"FEIT_POS_GIVEN_CACHED_TYPE {target}: {info.type}"
    let consumerNames ← forallTelescope (← getConstInfo consumer).type fun xs _ =>
      xs.mapM fun x => do pure (← getFVarLocalDecl x).userName
    let actorNames ← forallTelescope (← getConstInfo actor).type fun xs _ =>
      xs.mapM fun x => do pure (← getFVarLocalDecl x).userName
    unless consumerNames.size == 119 do throwError "Cached C telescope changed"
    let some value := (← getConstInfo `Feit.E8OriginalPositiveGivenUnequalR69.exists_original_positive_given_unequal_principal_matched).value? (allowOpaque := true)
      | throwError "Missing adapter VALUE"
    lambdaLetTelescope value fun context body => do
      let chargeRef ← IO.mkRef (0 : Nat)
      let strip (start : Expr) : MetaM Expr := do
        let mut current := start
        for _ in [:128] do
          let charges := (← chargeRef.get)+1
          chargeRef.set charges
          if charges > 65536 then throwError "Shared positive path budget exceeded"
          match current with
          | .mdata _ e => current := e
          | _ => return current
        throwError "Metadata peel bound exceeded"
      let split (start : Expr) : MetaM (Expr × Array Expr) := do
        let mut current := start
        let mut args : Array Expr := #[]
        for _ in [:256] do
          current ← strip current
          match current with
          | .app f a => args := args.push a; current := f
          | _ => return (current,args.reverse)
        throwError "Positive application bound exceeded"
      let localByName (name : Name) : MetaM Expr := do
        let mut found : Array Expr := #[]
        for x in context do
          if (← getFVarLocalDecl x).userName == name then found := found.push x
        unless found.size == 1 do throwError "Missing/duplicate original binder {name}"
        pure found[0]!
      let mut inputs : Nat := 0
      let mut lets : Array Name := #[]
      for x in context do
        let d ← getFVarLocalDecl x
        if d.isLet (allowNondep := true) then lets := lets.push d.userName else inputs := inputs+1
      unless inputs == 129 && lets == #[`hActor] do throwError "Stored adapter spine differs"
      let actorLocal ← localByName `hActor
      let some actorValue := (← getFVarLocalDecl actorLocal).value? (allowNondep := true) | throwError "Missing actor let VALUE"
      let (ah,aa) ← split actorValue
      unless ah.isConstOf actor && aa.size == actorNames.size do throwError "Not complete cached actor application"
      let (ch,ca) ← split body
      unless ch.isConstOf consumer && ca.size == 119 do throwError "Not complete cached GIVEN consumer"
      let slot (names : Array Name) (n : Name) : MetaM Nat := do
        let mut found : Array Nat := #[]
        for i in [:names.size] do
          if names[i]! == n then found := found.push i
        unless found.size == 1 do throwError "Cached binder not unique {n}"
        pure found[0]!
      let same (e : Expr) (n : Name) : MetaM Unit := do
        unless (← strip e) == (← localByName n) do throwError "Raw SAME binder differs {n}"
      let namedConsumer : Array Name := #[`G,`I,`X,`Y,`hSimple,`P,`b,`D,`C,`p,`hstruct,`hroot,`hlevi,`hproduct,`htwo,`hunramified,`hequal,`hG1,`hG2,`k,`pin,`F,`u,`hu,`lam,`hB,`hpositive,`hwhole,`hBasis,`hAbsolute,`H,`SC,`A,`E,`UH,`UC,`UA,`Jcanon,`cover,`product,`partitions,`q,`e,`hcover,`hproductTrace,`beta,`gamma,`a1,`a2,`hstable,`hJ,`hq,`hchart,`hfix1,`hfix2,`B,`hprincipal,`chi,`hHC,`pi,`hpi,`ζ,`hζ,`hline,`hp,`hPhi,`hN,`Kalg,`Dstar,`L,`coordinates,`sD,`rootStar,`rootCoroot,`dualAction,`hinput,`hpointOrder,`Qroot,`betaRoot,`hQroot,`hrootPositive,`hQcrystal,`hQreduced,`coordinate,`hinj,`hcoordinatePositive,`hcoverage,`hnatural,`hpairing,`hrootAction,`hchi,`hchiMoved,`aRoot,`f,`hFrob,`hcard,`weylAction,`hfaithful,`hactual]
      for n in namedConsumer do same ca[← slot consumerNames n]! n
      let projection (start : Expr) (indices : List Nat) : MetaM Unit := do
        let mut current := start
        for index in indices.reverse do
          current ← strip current
          match current with
          | .proj sn field value =>
            unless sn == ``And && field == index do throwError "Actor projection differs"
            current := value
          | _ =>
            let (head,args) ← split current
            let required := if index == 0 then ``And.left else ``And.right
            unless head.isConstOf required && args.size == 3 do throwError "Actor projection application differs"
            current := args[2]!
        unless (← strip current) == actorLocal do throwError "Actor projection is not SAME hActor"
      for (n,path) in #[(`hfull,[1,1,0]),(`hcenter,[1,1,1,0]),(`houter,[1,1,1,1,0]),(`hproper,[1,1,1,1,1])] do
        projection ca[← slot consumerNames n]! path
      let actorMap : Array (Name × Name) := #[(`G,`G),(`I,`I),(`X,`X),(`Y,`Y),(`P,`P),(`b,`b),(`D,`D),(`C,`C),(`p,`p),(`k,`k),(`pin,`pin),(`F,`F),(`a0,`aRoot),(`hFrob,`hFrob),(`f,`f),(`hcard,`hcard),(`K,`Kmodel),(`H,`Hmodel),(`Fp,`FpModel),(`ik,`ikModel),(`e,`eModel),(`x,`xModel),(`hpin,`hpinModel),(`hpositive,`hpositiveModel),(`natural,`naturalModel),(`hnormal,`hnormalModel),(`hgenerator,`hgeneratorModel)]
      for (an,on) in actorMap do same aa[← slot actorNames an]! on
      let (hh,ha) ← split aa[← slot actorNames `hf]!
      unless hh.isConstOf helper && ha.size == 6 do throwError "Degree positivity not from SAME checked helper"
      for (i,n) in #[(0,`k),(3,`p),(4,`f),(5,`hcard)] do same ha[i]! n
      for n in #[`hroot,`hproduct] do
        let (head,args) ← split aa[← slot actorNames n]!
        unless head == (← localByName n) && args.size == 1 do throwError "Structural signature application changed"
        same args[0]! `hstruct
      logInfo m!"FEIT_POS_GIVEN_ACTOR_TYPE {← inferType actorValue}"
      withOptions (fun o => o.setBool `pp.proofs true) do
        logInfo m!"FEIT_POS_GIVEN_ACTOR_APPLICATION {actorValue}"
        logInfo m!"FEIT_POS_GIVEN_C_APPLICATION {body}"
      let charges ← chargeRef.get
      logInfo m!"FEIT_POS_GIVEN_APPLICATION_PASS originalInputs=129 CArity=119 identityNamed=99 actorProjections=4 actorSelectedNames={actorMap.size} helperSelected=4of6 structuralApplications=2 charges={charges} cap=65536 wholeGraph=false importedExpansion=false"

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let some idx := env.getModuleIdx? `Feit.E8OriginalPositiveGivenUnequalR69 | throwError "Missing adapter module"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing adapter inventory"
    for target in data.constNames do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing inventory VALUE"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial owned declaration"
      for expr in #[info.type,value] do
        if expr.hasSorry || expr.hasSyntheticSorry || expr.hasMVar || expr.hasFVar || expr.hasLooseBVars then
          throwError "Unclean owned TYPE/VALUE"
      let axioms ← Lean.collectAxioms target
      for ax in axioms do
        unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected owned axiom"
      logInfo m!"FEIT_POS_GIVEN_INVENTORY {target} tenFlagsFalse=true safe=true partial=false axioms={axioms}"
      logInfo m!"FEIT_POS_GIVEN_INVENTORY_TYPE {target}: {info.type}"
      withOptions (fun o => o.setBool `pp.proofs true) do
        logInfo m!"FEIT_POS_GIVEN_INVENTORY_BODY {target}: {value}"
    logInfo m!"FEIT_POS_GIVEN_INVENTORY_COUNT {data.constNames.size}"
end Feit.Resume69E8OriginalPositiveGivenUnequalOwnR69
