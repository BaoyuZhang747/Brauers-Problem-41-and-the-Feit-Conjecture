import Feit.AxiomGate
import Feit.OddDOriginalCaseCDiagonalBoundaryR67

/-! Strict original C3 audit. The uniform GM boundary is an explicit Prop
whose full stored value is printed, not an axiom or supplied original outcome.
The SAME derived torus let and all six original result clauses are exposed.
All stored TYPE/VALUE expressions and unfiltered module inventory are checked.
-/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalCaseCDiagonalBoundaryR67.FixedQuotient,
      `Feit.OddDOriginalCaseCDiagonalBoundaryR67.fixedProduct,
      `Feit.OddDOriginalCaseCDiagonalBoundaryR67.rationalTorus,
      `Feit.OddDOriginalCaseCDiagonalBoundaryR67.CentralFixedBoundaryLaw,
      `Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
        !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
        !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains placeholder/free variable: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCaseCDiagonalBoundaryR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary
feit_report_type Feit.OddDOriginalCaseCDiagonalBoundaryR67.FixedQuotient
#print Feit.OddDOriginalCaseCDiagonalBoundaryR67.FixedQuotient
feit_report_type Feit.OddDOriginalCaseCDiagonalBoundaryR67.fixedProduct
#print Feit.OddDOriginalCaseCDiagonalBoundaryR67.fixedProduct
feit_report_type Feit.OddDOriginalCaseCDiagonalBoundaryR67.rationalTorus
#print Feit.OddDOriginalCaseCDiagonalBoundaryR67.rationalTorus
feit_report_type Feit.OddDOriginalCaseCDiagonalBoundaryR67.CentralFixedBoundaryLaw
#print Feit.OddDOriginalCaseCDiagonalBoundaryR67.CentralFixedBoundaryLaw
feit_report_type Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary
#print Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary

run_cmd do
  liftTermElabM do
    for (declaration,expected) in #[
        (`Feit.OddDOriginalCaseCDiagonalBoundaryR67.FixedQuotient,10),
        (`Feit.OddDOriginalCaseCDiagonalBoundaryR67.fixedProduct,10),
        (`Feit.OddDOriginalCaseCDiagonalBoundaryR67.rationalTorus,10),
        (`Feit.OddDOriginalCaseCDiagonalBoundaryR67.CentralFixedBoundaryLaw,0),
        (`Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary,38)] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        unless hypotheses.size == expected do
          throwError "Unexpected exact binder count at {declaration}: {hypotheses.size}"
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {declaration} {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration} {conclusion}"

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalCaseCDiagonalBoundaryR67.original_case_C_diagonal_boundary
    let info ← getConstInfo declaration
    let rec visit (expr : Expr) (nf nl : Nat) : MetaM Unit := do
      if nf + nl > 80 then throwError "C3 original outer binder traversal exceeded finite bound"
      match expr with
      | .forallE name domain body binderInfo =>
        withLocalDecl name binderInfo domain fun x => do
          logInfo m!"FEIT_CASE_C_DOMAIN {nf} {name}: {domain}"
          visit (body.instantiate1 x) (nf+1) nl
      | .letE name domain value body _ =>
        unless name == `T0 && nf == 38 && nl == 0 do
          throwError "Unexpected original C3 constructed context {name}/{nf}/{nl}"
        withLetDecl name domain value fun x => do
          logInfo m!"FEIT_CASE_C_CONTEXT {name}: {domain} := {value}"
          visit (body.instantiate1 x) nf (nl+1)
      | _ =>
        unless nf == 38 && nl == 1 do
          throwError "Unexpected original C3 outer counts {nf}/{nl}"
        unless expr.isAppOfArity ``Exists 2 do
          throwError "Expected original C3 boundary-map existential"
        let args := expr.getAppArgs
        let predicate := args[1]!
        unless predicate.isLambda do throwError "Expected literal boundary-map predicate"
        match predicate with
        | .lam name domain body binderInfo =>
          withLocalDecl name binderInfo domain fun q => do
            logInfo m!"FEIT_CASE_C_BOUNDARY_WITNESS {name}: {domain}"
            let mut tail := body.instantiate1 q
            for i in [:6] do
              let clause ← if i+1 < 6 then do
                unless tail.isAppOfArity ``And 2 do
                  throwError "Expected original C3 conjunction {i}"
                let xs := tail.getAppArgs
                tail := xs[1]!
                pure xs[0]!
              else pure tail
              if i == 0 then
                unless clause.isForall do throwError "Expected canonical representative evaluation"
              else if i == 1 then
                unless clause.isAppOf ``Function.Surjective do throwError "Expected derived surjectivity"
              else if i == 3 then
                unless clause.isAppOf ``LE.le do throwError "Expected central torus inclusion"
              else
                unless clause.isAppOfArity ``Eq 3 do throwError "Expected original equality {i}"
              logInfo m!"FEIT_CASE_C_RESULT clause{i}: {clause}"
            logInfo m!"FEIT_CASE_C_COUNTS forall={nf} lets={nl}"
        | _ => throwError "Unreachable original boundary predicate shape"
    withOptions (fun options => options.setBool `pp.explicit false) do
      visit info.type 0 0

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalCaseCDiagonalBoundaryR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module TYPE contains placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored module value: {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Module VALUE contains placeholder/free variable: {declaration}"
    logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
