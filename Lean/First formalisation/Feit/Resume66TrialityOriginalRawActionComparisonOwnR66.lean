import Feit.AxiomGate
import Feit.TrialityOriginalRawActionComparisonR66

/-! Strict own for the single actual-coordinate specialization.
The inferred ordinary Eq, all30 named input domains and the actual stored
comparison application are mandatory. The15 necessary construction values
include the two accepted raw coordinate providers at the SAME d.
No old42/33 diagnostic-retention contract or original-consumer pass is claimed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalRawActionComparisonR66.action_comparison] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "Expected a stored proof-valued definition {declaration}"
    liftTermElabM do
      unless (← isProp info.type) do
        throwError "Inferred selected type is not a proposition {declaration}"
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRawActionComparisonR66
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalRawActionComparisonR66.action_comparison
feit_report_type Feit.TrialityOriginalRawActionComparisonR66.action_comparison
#print Feit.TrialityOriginalRawActionComparisonR66.action_comparison

/-! No reduction of stored inputs or construction values. Inferred TYPE
may substitute source lets; VALUE must retain their exact original providers. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.TrialityOriginalRawActionComparisonR66.action_comparison
    let info ← getConstInfo target
    let some storedValue := info.value? (allowOpaque := true)
      | throwError "Missing selected proof value"
    let requiredContexts : Array Name := #[`a0, `E, `psiD, `Dd, `Ed, `psiL, `cU, `hcU, `I, `skew, `B1, `eN1, `eL1, `a1raw, `b1raw]
    let requiredInputs : Array Name := #[`K, `k, `D0, `F, `hQuotient, `hProduct, `E0, `sigma, `tauL, `iLevi, `hFL, `y0, `m, `hroot, `hDomainG, `H, `theta, `d, `hpower, `hrestrict, `hpowerL, `Avary, `hProdReductive, `hVaryParabolic, `hProdLevi, `hVaryComplete, `hVaryRadical, `hProdPositive, `hUpper1trace, `hLower1]
    let rec visitType (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Inferred-type traversal exceeded 256 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hRadical, `hAction, `hMatched, `hInferred, `hConverted].contains n || requiredContexts.contains n then
            throwError "Unexpected supplied action/context outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            if requiredInputs.contains n then
              logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
            return (← visitType fuel (body.instantiate1 x)).push n
        | .letE n t value body nondep =>
          logInfo m!"FEIT_INFERRED_RESULT_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x =>
            visitType fuel (body.instantiate1 x)
        | .mdata _ body => visitType fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          unless e.getAppFn.isConstOf ``Eq do
            throwError "Inferred result must be ordinary Eq, not True/HEq/existential"
          let args := e.getAppArgs
          -- Diagnostic only: inspect raw constructors/head names, without WHNF,
          -- zeta substitution, metadata removal in the assertion, or full printing.
          let describe (x : Expr) : MetaM String := do
            match x with
            | .bvar n => return s!"bvar:{n}"
            | .fvar _ => return s!"fvar:{(← getFVarLocalDecl x).userName}"
            | .mvar _ => return "mvar"
            | .sort _ => return "sort"
            | .const n _ => return s!"const:{n}"
            | .app _ _ => return "app"
            | .lam n _ _ _ => return s!"lam:{n}"
            | .forallE n _ _ _ => return s!"forall:{n}"
            | .letE n _ _ _ _ => return s!"let:{n}"
            | .lit _ => return "lit"
            | .mdata _ _ => return "mdata"
            | .proj n i _ => return s!"proj:{n}:{i}"
          let rec inspectRaw (fuel : Nat) (label : String) (x : Expr) : MetaM Unit := do
            let shape ← describe x
            let head ← describe x.getAppFn
            logInfo m!"FEIT_ACTION_RAW_EXPR {label}: shape={shape} head={head} appArgs={x.getAppArgs.size}"
            match fuel, x with
            | fuel + 1, .mdata _ body => inspectRaw fuel (label ++ ".mdataBody") body
            | _, _ => pure ()
          logInfo m!"FEIT_ACTION_EQ_ARGUMENT_COUNT {args.size}"
          for index in [:min args.size 3] do
            inspectRaw 4 s!"EqArg{index}" args[index]!
          unless args.size == 3 do
            throwError "Expected exactly three ordinary Eq arguments"
          -- The actual carrier starts with a stored let I. Preserve its local
          -- declaration while visiting the body; never unfold or zeta-reduce it.
          let rec checkCarrier (fuel : Nat) (x : Expr) : MetaM (Array Name) := do
            match fuel with
            | 0 => throwError "Actual action carrier exceeded 64 stored nodes"
            | fuel + 1 =>
              match x with
              | .letE n t v body nondep =>
                logInfo m!"FEIT_ACTION_CARRIER_CONTEXT {n}: {t} := {v}"
                withLetDecl n t v (nondep := nondep) fun carrierLocal => do
                  let names ← checkCarrier fuel (body.instantiate1 carrierLocal)
                  return #[n] ++ names
              | .mdata _ body => checkCarrier fuel body
              | _ =>
                unless x.getAppFn.isConstOf ``MonoidHom do
                  throwError "Expected terminal MonoidHom under actual carrier lets"
                logInfo m!"FEIT_ACTION_CARRIER_TERMINAL {x}"
                return #[]
          let carrierContexts ← checkCarrier 64 args[0]!
          unless carrierContexts[0]? == some `I do
            throwError "Expected observed original I context in action carrier"
          logInfo m!"FEIT_ACTION_CARRIER_CONTEXTS_PASS {carrierContexts}"
          unless args[1]!.getAppFn.isConstOf ``Feit.TrialityVaryingRawActionR63.rawAction do
            throwError "Inferred left endpoint is not the actual accepted rawAction"
          unless args[2]!.getAppFn.isConstOf ``MonoidHom.comp &&
              (Expr.find? (fun x => x.isConstOf ``Feit.EvenDOriginalBDRNormalTraceR57.modelAction) args[2]!).isSome do
            throwError "Inferred right endpoint lost the actual modelAction composition"
          logInfo m!"FEIT_STORED_ACTION_RESULT {target}: actual rawAction = modelAction.comp"
          return #[]
    let rec visitValue (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored proof traversal exceeded 256 nodes"
      | fuel + 1 =>
        match e with
        | .lam n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_VALUE_INPUT {n}: {t}"
            let result ← visitValue fuel (body.instantiate1 x)
            return (result.1, result.2.push n)
        | .letE n t value body nondep =>
          let expectedHead : Option Name :=
            if n == `a0 then some ``Feit.FiniteModelFixedActionR12.fixedAut
            else if n == `psiD then some ``Feit.TrialityOriginalGeometricActionR57.correctedEnd
            else if n == `Dd then some ``Feit.TrialityOriginalTerminalFModelR58.withEnd
            else if n == `Ed then some ``Feit.TrialityOriginalTerminalFModelR58.parabolicWithEnd
            else if n == `psiL then some ``Feit.GroupSchemeInnerEndR12.innerEnd
            else if n == `cU then some ``Feit.EvenDOriginalLeviRadicalActionR57.leviRadical
            else if n == `hcU then some ``Feit.EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
            else if n == `I then some ``Feit.EvenDOriginalDLOperatorR57.varyingInput
            else if n == `skew then some ``Feit.EvenDTrialityVaryingSkewSourceR55.toSkewData
            else if n == `B1 then some ``Feit.EvenDOriginalProductModelsR58.varyingProductModel
            else if n == `eN1 then some ``Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv
            else if n == `eL1 then some ``Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv
            else if n == `a1raw || n == `b1raw then some ``Feit.HomogeneousSkewLangTranslationR8.pointTuple
            else none
          if let some expected := expectedHead then
            unless (Expr.find? (fun x => x.isConstOf expected) value).isSome do
              throwError "Stored necessary construction {n} lost provider {expected}"
            logInfo m!"FEIT_STORED_ORIGINAL_PROVIDER {n}: {expected}"
          if n == `eN1 || n == `eL1 then
            let expected := if n == `eN1 then
              ``Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv
              else ``Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv
            unless value.getAppFn.isConstOf expected do
              throwError "Coordinate {n} is not the accepted raw provider value"
            let args := value.getAppArgs
            unless !args.isEmpty do throwError "Missing coordinate arguments"
            let .fvar fid := args[args.size - 1]!
              | throwError "Coordinate {n} is not applied to actual local d"
            let some decl := (← getLCtx).find? fid
              | throwError "Missing coordinate d context"
            unless decl.userName == `d do
              throwError "Coordinate {n} changed OriginalGeometricData"
          if n == `skew then
            let args := value.getAppArgs
            unless value.getAppFn.isConstOf ``Feit.EvenDTrialityVaryingSkewSourceR55.toSkewData && !args.isEmpty do
              throwError "Skew is not the literal toSkewData application"
            let .fvar fid := args[args.size - 1]!
              | throwError "Skew is not applied to constructed I"
            let some decl := (← getLCtx).find? fid
              | throwError "Missing actual Input local"
            unless decl.userName == `I do throwError "Skew changed its actual Input"
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visitValue fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visitValue fuel body
        | _ =>
          unless e.getAppFn.isConstOf ``Feit.TrialityVaryingActionReindexR63.action_reindex do
            throwError "Stored value is not the complete accepted comparison application"
          let args := e.getAppArgs
          unless args.size == 36 do throwError "Expected all36 arguments of the stored comparison"
          let directLocals : Array (Nat × Name) := #[
            (0, `K), (1, `k), (6, `Dd), (8, `F), (9, `hpower),
            (10, `hQuotient), (11, `hProduct), (12, `Ed), (13, `cU), (14, `hcU),
            (21, `iLevi), (22, `psiL), (23, `hrestrict), (24, `hpowerL),
            (25, `Avary), (26, `hProdReductive), (27, `hVaryParabolic),
            (28, `hProdLevi), (29, `hVaryComplete), (30, `hVaryRadical),
            (31, `hProdPositive)]
          let currentContext ← getLCtx
          for (position, expectedName) in directLocals do
            let rawArgument := args[position]!
            let checkedArgument ← if position == 13 then do
              let rawHead := match rawArgument.getAppFn with
                | .const name _ => name
                | _ => Name.anonymous
              logInfo m!"FEIT_ACTION_CU_COERCION_RAW isApp={rawArgument.isApp} head={rawHead} args={rawArgument.getAppNumArgs}"
              unless rawArgument.getAppFn.isConstOf ``DFunLike.coe &&
                  rawArgument.getAppNumArgs == 5 do
                throwError "Expected the registered five-argument DFunLike coercion of cU"
              let coeArgs := rawArgument.getAppArgs
              unless coeArgs[3]!.getAppFn.isConstOf ``MonoidHom.instFunLike do
                throwError "Expected the canonical MonoidHom function-coercion instance"
              pure coeArgs[4]!
            else pure rawArgument
            let .fvar fid := checkedArgument
              | throwError "Comparison argument {position} is not local {expectedName}"
            let some decl := currentContext.find? fid
              | throwError "Missing comparison argument context {expectedName}"
            unless decl.userName == expectedName do
              throwError "Comparison argument {position} changed from {expectedName}"
          unless args[19]!.getAppFn.isConstOf ``Feit.TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv &&
              args[20]!.getAppFn.isConstOf ``Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv do
            throwError "Comparison lost the original finite upper/lower coordinate providers"
          logInfo m!"FEIT_STORED_CALL_ARGUMENTS {target}:36 total;21 expected locals (argument13 through the checked canonical coercion) and2 original finite coordinate heads checked; remaining explicit r/exact projection arguments independently source-reviewed"
          let lctx ← getLCtx
          let expected : Array Name := #[`eN1, `eL1, `hUpper1trace, `hLower1]
          for i in [:4] do
            let .fvar fid := args[args.size - 4 + i]!
              | throwError "Comparison coordinate/proof argument is not the actual local {expected[i]!}"
            let some decl := lctx.find? fid
              | throwError "Missing comparison local argument"
            unless decl.userName == expected[i]! do
              throwError "Comparison final argument changed from {expected[i]!}"
          logInfo m!"FEIT_STORED_COMPARISON_VALUE {target}: full action_reindex, SAME eN1/eL1/hUpper1trace/hLower1"
          return (#[], #[])
    let typeInputs ← visitType 256 info.type
    let (valueContexts, valueInputs) ← visitValue 256 storedValue
    for n in requiredInputs do
      unless (typeInputs.filter (· == n)).size == 1 && (valueInputs.filter (· == n)).size == 1 do
        throwError "Input {n} missing/duplicated in inferred TYPE or stored VALUE"
    for n in requiredContexts do
      unless (valueContexts.filter (· == n)).size == 1 do
        throwError "Necessary construction {n} missing/duplicated in stored VALUE"
    unless valueContexts.size == 15 do
      throwError "Expected exactly15 necessary stored construction lets"
    unless typeInputs.size == 37 && valueInputs.size == 37 do
      throwError "Expected37 TYPE forall/VALUE lambda binders (30names plus7classes)"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {valueContexts.size} VALUE contexts; {typeInputs.size} TYPE forall binders; {valueInputs.size} VALUE lambdas; all30 named domains retained in both"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalRawActionComparisonR66] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

