import Feit.AxiomGate
import Feit.TrialityOriginalRawCoordinatesR66

/-! First strict-own of two result-bearing original raw coordinate values.
The smaller contract checks their necessary original context and literal
raw fixed-point carriers. It does not require unused constant-model lets.
Every stored/generated module value remains mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv, `Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalRawCoordinatesR66
feit_report_type Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv
#print Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv
feit_report_type Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv
#print Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv

run_cmd do
  liftTermElabM do
    let selected := #[(`Feit.TrialityOriginalRawCoordinatesR66.rawUpperEquiv,
        `Feit.TrialityOriginalGeometricCoordinatesR58.upperEquiv),
      (`Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv,
        `Feit.TrialityOriginalGeometricCoordinatesR58.lowerEquiv)]
    let requiredInputs : Array Name := #[`K, `k, `G, `L, `i, `sigma, `F, `FL,
      `tauL, `hFL, `y0, `m, `hroot, `hDomainG, `H, `theta, `d]
    let forbiddenInputs : Array Name := #[`B0, `B1, `hAction, `hRadical, `hUpper,
      `hLower, `eU, `eM, `hGeometry, `Aconst, `V, `j, `qImage]
    for (target, parent) in selected do
      let info ← getConstInfo target
      match info with
      | .defnInfo _ => pure ()
      | _ => throwError "Expected a stored coordinate definition {target}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing stored coordinate value {target}"
      let rec visitType (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Coordinate type traversal exceeded 128 nodes"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if forbiddenInputs.contains n then
              throwError "Unexpected supplied coordinate/outcome/model input {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_COORDINATE_INPUT {target} {n}: {t}"
              let found ← visitType fuel (body.instantiate1 x)
              return found.push n
          | .letE .. => throwError "Unexpected outer constructed let in small coordinate type"
          | .mdata _ body => visitType fuel body
          | _ =>
            logInfo m!"FEIT_COORDINATE_RESULT {target}: {e}"
            let proposition ← isProp e
            unless !proposition && e.getAppFn.isConstOf ``MulEquiv do
              throwError "Expected a non-Prop actual MulEquiv result"
            let args := e.getAppArgs
            unless args.size == 4 do
              throwError "Unexpected MulEquiv argument shape"
            let domain := args[0]!
            let codomain := args[1]!
            let actualNormal := (Expr.find? (fun x =>
              x.isConstOf ``Feit.EvenDOriginalAmbientFibreR44.normal) domain).isSome
            let rawFixed := (Expr.find? (fun x =>
              x.isConstOf ``Feit.GroupSchemeFixedPointActionR8.fixedPoints) codomain).isSome
            let rawMap := (Expr.find? (fun x =>
              x.isConstOf ``Feit.HomogeneousQuotientProductNaturalityR8.groupMap) codomain).isSome
            let rawStep := (Expr.find? (fun x =>
              x.isConstOf ``Feit.HomogeneousQuotientSkewWordR8.ambientStep) codomain).isSome
            let lower := target == `Feit.TrialityOriginalRawCoordinatesR66.rawLowerEquiv
            if lower then
              unless (Expr.find? (fun x => x.isConstOf ``Subgroup.subgroupOf) domain).isSome do
                throwError "Lower coordinate lost the actual subgroupOf source"
            unless actualNormal && rawFixed && rawMap && rawStep do
              throwError "Coordinate result lost its actual source/raw product fixed-point carrier"
            logInfo m!"FEIT_COORDINATE_RESULT_PASS {target}: MulEquiv; isProp=false; actual normal source; raw groupMap fixedPoints"
            return #[]
      let foundType ← visitType 128 info.type
      for n in requiredInputs do
        unless (foundType.filter (· == n)).size == 1 do
          throwError "Expected exactly one necessary original type input {n}"
      unless foundType.size == 24 do
        throwError "Expected17 named inputs plus7 inherited class instances"
      let rec visitValue (fuel : Nat) (e : Expr) (originalData : Option Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Coordinate value traversal exceeded128 nodes"
        | fuel + 1 =>
          match e with
          | .lam n t body bi =>
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_COORDINATE_VALUE_INPUT {target} {n}: {t}"
              let dValue := if n == `d then some x else originalData
              let found ← visitValue fuel (body.instantiate1 x) dValue
              return found.push n
          | .letE .. => throwError "Unexpected outer coordinate value let"
          | .mdata _ body => visitValue fuel body originalData
          | _ =>
            logInfo m!"FEIT_COORDINATE_VALUE_RESULT {target}: {e}"
            let some dValue := originalData
              | throwError "Stored coordinate value lost SAME original d"
            unless e.getAppFn.isConstOf ``MulEquiv.trans do
              throwError "Expected the exact two-factor coordinate composition"
            let args := e.getAppArgs
            unless args.size >= 2 do
              throwError "Missing two coordinate composition factors"
            let original := args[args.size - 2]!
            let transport := args[args.size - 1]!
            unless original.getAppFn.isConstOf parent && original.getAppArgs.back! == dValue do
              throwError "Stored coordinate lost SAME passed parent applied to d"
            unless transport.getAppFn.isConstOf ``MulEquiv.subgroupCongr do
              throwError "Expected literal fixed-point subgroupCongr transport"
            let environment ← getEnv
            let moduleName := `Feit.TrialityOriginalRawCoordinatesR66
            let some moduleIndex := environment.getModuleIdx? moduleName
              | throwError "Missing coordinate module provenance"
            let requiredTransport : Array Name :=
              #[``Feit.HomogeneousQuotientSkewWordR8.groupMap_eq_skew,
                ``Eq.symm, ``congrArg]
            let proofArgument := transport.getAppArgs.back!
            withOptions (fun opts => opts.setBool `pp.proofs true) do
              logInfo m!"FEIT_COORDINATE_TRANSPORT_ROOT {target}: {proofArgument}"
            let rec inspectProofs (fuel : Nat) (pending : List (Name × Expr))
                (seen : Array Name) (found : Array Name) : MetaM (Array Name × Array Name) := do
              match pending with
              | [] => return (found, seen)
              | (origin, proofValue) :: rest =>
                match fuel with
                | 0 => throwError "Reachable SAME-module proof graph exceeded64 nodes"
                | fuel + 1 =>
                  let constants := proofValue.getUsedConstants
                  let mut hits := found
                  let mut visited := seen
                  let mut todo := rest
                  logInfo m!"FEIT_COORDINATE_TRANSPORT_CONSTANTS {target} {origin}: {constants}"
                  for name in constants do
                    if requiredTransport.contains name && !hits.contains name then
                      hits := hits.push name
                      logInfo m!"FEIT_COORDINATE_TRANSPORT_REQUIRED {target} {origin}: {name}"
                    if environment.getModuleIdxFor? name == some moduleIndex then
                      logInfo m!"FEIT_COORDINATE_TRANSPORT_LOCAL_EDGE {target} {origin}: {name}"
                      unless visited.contains name do
                        visited := visited.push name
                        let proofInfo ← getConstInfo name
                        let some storedProof := proofInfo.value? (allowOpaque := true)
                          | throwError "Reachable SAME-module declaration has no stored value: {name}"
                        let proofValued ← isProp proofInfo.type
                        unless !proofInfo.type.hasSorry && !proofInfo.type.hasSyntheticSorry &&
                            !storedProof.hasSorry && !storedProof.hasSyntheticSorry &&
                            !proofInfo.type.hasMVar && !storedProof.hasMVar do
                          throwError "Reachable stored declaration contains a placeholder: {name}"
                        logInfo m!"FEIT_COORDINATE_TRANSPORT_PRESENCE {name}: valuePresent=true; isProp={proofValued}"
                        logInfo m!"FEIT_COORDINATE_TRANSPORT_FLAGS {name}: typeSorry={proofInfo.type.hasSorry} typeSynthetic={proofInfo.type.hasSyntheticSorry} valueSorry={storedProof.hasSorry} valueSynthetic={storedProof.hasSyntheticSorry} typeMVar={proofInfo.type.hasMVar} valueMVar={storedProof.hasMVar}"
                        withOptions (fun opts => opts.setBool `pp.proofs true) do
                          logInfo m!"FEIT_COORDINATE_TRANSPORT_TYPE {name}: {proofInfo.type}"
                        if proofValued then
                          withOptions (fun opts => opts.setBool `pp.proofs true) do
                            logInfo m!"FEIT_COORDINATE_TRANSPORT_VALUE {name}: {storedProof}"
                          todo := todo ++ [(name, storedProof)]
                        else
                          logInfo m!"FEIT_COORDINATE_TRANSPORT_NONPROP_BOUNDARY {name}: excluded from proof-value traversal; stored value present and six flags checked; mandatory full inventory unchanged"
                    else
                      logInfo m!"FEIT_COORDINATE_TRANSPORT_EXTERNAL_EDGE {target} {origin}: {name}; value not unfolded; module axiom and existing parent gates remain"
                  inspectProofs fuel todo visited hits
            let (foundTransport, visitedLocalValues) ← inspectProofs 64 [(target, proofArgument)] #[] #[]
            for required in requiredTransport do
              unless foundTransport.contains required do
                throwError "Required transport constant absent from exact reachable SAME-module value graph: {required}"
            logInfo m!"FEIT_COORDINATE_TRANSPORT_PASS {target}: all3 required constants; {visitedLocalValues.size} SAME-module stored declarations inspected;64 proof-expression bound; no nonProp or external value unfolding"
            logInfo m!"FEIT_COORDINATE_VALUE_PASS {target}: parent(d).trans subgroupCongr(congrArg fixedPoints groupMap_eq_skew.symm); exact local stored-proof graph checked"
            return #[]
      let foundValue ← visitValue 128 value none
      for n in requiredInputs do
        unless (foundValue.filter (· == n)).size == 1 do
          throwError "Expected exactly one necessary original value input {n}"
      unless foundValue.size == 24 do
        throwError "Expected same24 stored coordinate lambdas"
      logInfo m!"FEIT_COORDINATE_CONTEXT_PASS {target}:24forall/24lambda;17original names;0outerlets; source/value/result inspected"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalRawCoordinatesR66] do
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

