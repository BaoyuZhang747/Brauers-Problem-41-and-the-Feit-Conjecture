import Feit.AxiomGate
import Feit.OddDOriginalPinnedCoordinateMapsR67

/-! Strict original pinned-coordinate audit. Expected69 original binders and
one actual eN let, four constructed witnesses and13 result clauses are exposed
without reducing the input telescope. All stored module declarations are
checked. Result-head/provider guards supplement complete source/output review;
they are not a claim to automated semantic verification of every matrix term. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction_val,
      `Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing pinned-coordinate stored theorem"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
        !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
        !info.type.hasFVar && !value.hasFVar do
      throwError "Selected pinned-coordinate expression has placeholder/free variable"

feit_assert_module_axioms Feit.OddDOriginalPinnedCoordinateMapsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
feit_report_type Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction_val
#print Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction_val
feit_report_type Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
#print Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
#print Feit.OddDOriginalPinnedCoordinateMapsR67.primeTransporter
#print Feit.OddDOriginalPinnedCoordinateMapsR67.graphTransporter
#print Feit.OddDOriginalPinnedCoordinateMapsR67.pinnedPoint
#print Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 69 do throwError "Unexpected ordinary pinned count {hypotheses.size}"
      withOptions (fun o => o.setBool `pp.explicit false) do
        for hypothesis in hypotheses do
          let typ ← inferType hypothesis
          logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis}: {typ}"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
    let info ← getConstInfo declaration
    let required : Array Name := #[`S,`F,`K,`H,`H0,`T,`G,`hAlgClosed,`p,`hpPrime,
      `hp,`algebraPF,`algebraPK,`towerPFK,`f,`n,`hf,`hcard,`hn,`lengths,`a,`ha,
      `hodd,`hdim,`sigmaP,`hSigmaP,`phi0,`gamma0,`hcomm,`hgamma2,`e,`pi0,`piK,
      `ePin,`C,`Q,`B0,`hPhi0,`hGamma0,`hCover,`hGram,`hB0,`hQGram,`hQdet,`hQ2,
      `hQPrime,`hBasis,`j,`FH,`FT,`FZ,`hFZ,`hjF,`hPinnedF,`N,`model,`hN,`hj]
    let find (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n)
        | throwError "Missing original pinned domain {n}"
      pure pair.2
    let rec results (expr : Expr) (xs : Array (Name × Expr)) (ws : Array Expr)
        (eN : Expr) : MetaM Unit := do
      if ws.size < 4 then
        unless expr.isAppOfArity ``Exists 2 do throwError "Expected constructed pinned witness"
        let args := expr.getAppArgs
        let .lam name domain body binderInfo := args[1]!
          | throwError "Expected pinned witness lambda"
        if ws.size == 0 then
          let index ← mkAppM ``Feit.CenteredJordanSumR2.Index #[← find xs `lengths]
          let mat ← mkAppM ``Matrix #[index,index,← find xs `F]
          let units ← mkAppOptM ``Units #[some mat, none]
          unless ← isDefEq domain units do throwError "Witness is not SAME finite-field chain matrix"
        else if ws.size == 1 then
          unless ← isDefEq domain (← inferType ws[0]!) do throwError "Graph matrix carrier changed"
        else
          let eNT ← inferType eN
          unless eNT.isAppOf ``MulEquiv do throwError "Expected original Spin-to-N equivalence"
          let nCarrier := eNT.getAppArgs[1]!
          let aut ← mkAppOptM ``MulAut #[some nCarrier, none]
          unless ← isDefEq domain aut do throwError "Actor witness is not an automorphism of GIVEN N"
        logInfo m!"FEIT_PINNED_WITNESS {ws.size} {name}: {domain}"
        withLocalDecl name binderInfo domain fun w => results (body.instantiate1 w) xs (ws.push w) eN
      else
        let ep ← mkAppM ``Feit.OddDOriginalPinnedCoordinateMapsR67.primeTransporter
          #[← find xs `C,← find xs `sigmaP]
        let eg ← mkAppM ``Feit.OddDOriginalPinnedCoordinateMapsR67.graphTransporter
          #[← find xs `C,← find xs `Q]
        let mut tail := expr
        for i in [:13] do
          let clause ← if i+1 < 13 then do
            unless tail.isAppOfArity ``And 2 do throwError "Expected original pinned conjunction {i}"
            let args := tail.getAppArgs
            tail := args[1]!
            pure args[0]!
          else pure tail
          if i < 5 then
            unless clause.isAppOfArity ``Eq 3 do throwError "Expected pinned coordinate equality {i}"
          else
            unless clause.isForall do throwError "Expected original all-point law {i}"
          if i < 2 then
            let args := clause.getAppArgs
            let index ← mkAppM ``Feit.CenteredJordanSumR2.Index #[← find xs `lengths]
            let scalarMap ← mkAppOptM ``algebraMap
              #[some (← find xs `F), some (← find xs `K), none, none, none]
            let unitMap ← mkAppOptM ``Feit.FiniteFieldFixedMatricesR3.unitEmbedding
              #[some (← find xs `F), some (← find xs `K), none, none,
                some index, none, none, some scalarMap]
            let expectedImage ← mkAppM ``DFunLike.coe #[unitMap, ws[i]!]
            unless ← isDefEq args[1]! expectedImage do
              throwError "Embedding is not the SAME original field map applied to the returned finite matrix"
            unless ← isDefEq args[2]! (if i == 0 then ep else eg) do
              throwError "Pinned transporter changed"
          if i == 9 || i == 10 || i == 11 || i == 12 then
            let .forallE _ domain _ _ := clause | throwError "Expected GIVEN-N variable"
            let eNT ← inferType eN
            unless ← isDefEq domain eNT.getAppArgs[1]! do throwError "Final law changed the GIVEN-N carrier"
          logInfo m!"FEIT_PINNED_RESULT clause{i}: {clause}"
    let rec visit (expr : Expr) (nf nl : Nat) (xs : Array (Name × Expr)) : MetaM Unit := do
      if nf+nl > 96 then throwError "Pinned finite outer traversal exceeded"
      match expr with
      | .forallE name domain body binderInfo =>
        if nl != 0 then throwError "Unexpected binder after original pinned let"
        withLocalDecl name binderInfo domain fun x => do
          logInfo m!"FEIT_PINNED_DOMAIN {nf} {name}: {domain}"
          visit (body.instantiate1 x) (nf+1) nl (xs.push (name,x))
      | .letE name domain value body _ =>
        unless nf == 69 && nl == 0 && name == `eN do throwError "Unexpected original pinned context"
        unless value.isAppOf ``Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN do
          throwError "eN is not the cached SAME original Spin equivalence"
        let expected ← mkAppM ``Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinEquivN
          #[← find xs `j, ← find xs `FH, ← find xs `FT, ← find xs `FZ,
            ← find xs `hFZ, ← find xs `hjF, ← find xs `N, ← find xs `model,
            ← find xs `hN, ← find xs `hj]
        unless ← isDefEq value expected do
          throwError "Original eN is not the SAME full spinEquivN application"
        logInfo m!"FEIT_PINNED_CONTEXT {name}: {domain} := {value}"
        withLetDecl name domain value fun en => do
          for name in required do discard (find xs name)
          unless required.size == 58 do throwError "Audit required-name count changed"
          logInfo m!"FEIT_PINNED_COUNTS foralls={nf} lets=1 required={required.size}"
          results (body.instantiate1 en) xs #[] en
      | _ => throwError "Original pinned input telescope terminated before literal eN"
    withOptions (fun o => o.setBool `pp.explicit false) do visit info.type 0 0 #[]

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalPinnedCoordinateMapsR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing pinned-coordinate inventory module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing pinned-coordinate inventory data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE has placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored pinned-coordinate value: {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Module VALUE has placeholder/free variable: {declaration}"
    logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
