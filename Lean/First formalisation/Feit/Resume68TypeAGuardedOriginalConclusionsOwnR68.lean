import Feit.AxiomGate
import Feit.TypeALinearGuardedOriginalConclusionR68
import Feit.TypeAUnitaryGuardedOriginalConclusionR68

/-! Focused audit of the two guarded original dispatchers. Guarded geometry
providers remain explicit original obligations. The tests below do not prove
those providers or promote them to reference theorems. Every current generated
declaration is included; no old proof is recompiled by this audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  liftTermElabM do
    for ns in #[`Feit.TypeALinearGuardedOriginalConclusionR68,
        `Feit.TypeAUnitaryGuardedOriginalConclusionR68] do
      for suffix in #[`GuardedProperLeviSource, `original_conclusion] do
        let declaration := ns ++ suffix
        let info ← getConstInfo declaration
        let some value := info.value? (allowOpaque := true)
          | throwError "Missing selected stored value {declaration}"
        match suffix, info with
        | `GuardedProperLeviSource, .defnInfo _ => pure ()
        | `original_conclusion, .thmInfo _ => pure ()
        | _, _ => throwError "Wrong selected declaration kind {declaration}"
        unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
            !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
            !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
          throwError "Selected stored placeholder {declaration}"
        logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
        logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
        logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
        withOptions (fun options => options.setBool `pp.proofs true) do
          logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
        logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"

feit_assert_module_axioms Feit.TypeALinearGuardedOriginalConclusionR68
feit_assert_module_axioms Feit.TypeAUnitaryGuardedOriginalConclusionR68
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearGuardedOriginalConclusionR68.original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitaryGuardedOriginalConclusionR68.original_conclusion

run_cmd do
  liftTermElabM do
    let get (xs : Array Expr) (n : Name) : MetaM Expr := do
      let mut selected : Array Expr := #[]
      for x in xs do
        if (← getFVarLocalDecl x).userName == n then selected := selected.push x
      unless selected.size == 1 do throwError "Expected one actual input {n}, got {selected.size}"
      return selected[0]!
    for ns in #[`Feit.TypeALinearGuardedOriginalConclusionR68,
        `Feit.TypeAUnitaryGuardedOriginalConclusionR68] do
      let target := ns ++ `original_conclusion
      let provider := ns ++ `GuardedProperLeviSource
      forallTelescope (← getConstInfo target).type fun xs conclusion => do
        for x in xs do
          logInfo m!"FEIT_ORIGINAL_INPUT {target}: {(← getFVarLocalDecl x).userName}: {← inferType x}"
        let chi ← get xs `chi
        let chiType ← inferType chi
        unless chiType.isAppOfArity ``Feit.Irr 2 do
          throwError "Original character is not Irr on one actual group"
        let actualGroup := chiType.getAppArgs[0]!
        let realization ← mkAppM ``Feit.Irr.realization #[chi]
        let actor ← mkAppM ``Feit.SelectorStabilizerGeometryR2.automorphisms #[chi]
        let matched ← mkAppM ``Feit.CyclotomicMatchedPairRealization #[actualGroup,realization,actor]
        let expected ← mkAppM ``Nonempty #[matched]
        unless ← isDefEq conclusion expected do
          throwError "Result is not SAME original chi/full automorphisms"
        let sourceType ← inferType (← get xs `hSource)
        unless sourceType.getAppFn.isConstOf provider do
          throwError "Main source does not use the new guarded provider"
        for n in #[`F,`L,`n,`hn,`hn3,`hBrauer] do
          discard <| get xs n
        for x in xs do
          if ← isDefEq (← inferType x) conclusion then
            throwError "Direct desired-conclusion input in {target}"
        logInfo m!"FEIT_ORIGINAL_RESULT_PASS {target}: inputs={xs.size}; group={actualGroup}; chi={chi}; actor={actor}; conclusion={conclusion}"
      let some value := (← getConstInfo provider).value? (allowOpaque := true)
        | throwError "Missing guarded provider body"
      lambdaLetTelescope value fun params body => do
        unless body.isAppOfArity ``And 2 do
          throwError "Expected exactly two guarded source branches"
        for x in params do
          let d ← getFVarLocalDecl x
          logInfo m!"FEIT_PROVIDER_CONTEXT {provider}: {d.userName}: {d.type}"
          if let some v := d.value? then logInfo m!"FEIT_PROVIDER_CONTEXT_VALUE {provider}: {d.userName}: {v}"
        for (branch, names) in #[(body.getAppArgs[0]!, #[`lam,`hAbove,`hno,`hNonSingle]),
            (body.getAppArgs[1]!, #[`lam,`hAbove,`hgraphE,`u,`hu,`hmoved])] do
          forallTelescopeReducing branch fun xs conclusion => do
            unless xs.size == names.size do
              throwError "Wrong actual guarded branch arity: {xs.size} versus {names.size}"
            for i in [:xs.size] do
              let d ← getFVarLocalDecl xs[i]!
              unless d.userName == names[i]! do throwError "Guard name/order mismatch {d.userName}"
              logInfo m!"FEIT_GUARDED_DOMAIN {provider}: {i}: {d.userName}: {d.type}"
              if ← isDefEq d.type conclusion then throwError "Direct provider outcome assumption"
            unless conclusion.getAppFn.isConstOf ``Exists do
              throwError "Expected original geometric existence, not a matched conclusion"
            logInfo m!"FEIT_GUARDED_BRANCH_PASS {provider}: names={names}; result={conclusion}"

run_cmd do
  liftTermElabM do
    let scan (label : Name) (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw dispatcher scan exceeded65536 nodes {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t b _ | .forallE _ t b _ => pending := t :: b :: pending
          | .letE _ t v b _ => pending := t :: v :: b :: pending
          | .mdata _ b | .proj _ _ b => pending := b :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_DISPATCH_SCAN {label}: distinctNodes={(65536-fuel : Nat)}"
      return found
    for (target, required) in #[
      (`Feit.TypeALinearGuardedOriginalConclusionR68.original_conclusion,
       #[`Feit.TypeALinearStandardReductionR45.original_standard_reduction,
         `Feit.TypeALinearNoGraphRawInputR46.original_matched_of_input,
         `Feit.TypeALinearMixedRawInputR45.original_matched_of_input]),
      (`Feit.TypeAUnitaryGuardedOriginalConclusionR68.original_conclusion,
       #[`Feit.TypeAUnitaryStandardReductionR45.original_standard_reduction,
         `Feit.TypeAUnitaryNoGraphRawInputR46.original_matched_of_input,
         `Feit.TypeAUnitaryMixedRawInputR46.original_matched_of_input])] do
      let some value := (← getConstInfo target).value? (allowOpaque := true)
        | throwError "Missing dispatcher VALUE {target}"
      let found ← scan target value
      for n in required do
        unless found.contains n do throwError "Missing retained actual branch provider {n}"
      logInfo m!"FEIT_DISPATCH_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TypeALinearGuardedOriginalConclusionR68,
      `Feit.TypeAUnitaryGuardedOriginalConclusionR68] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing exact current module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing current module inventory {moduleName}"
    unless moduleData.constNames.contains (moduleName ++ `GuardedProperLeviSource) &&
        moduleData.constNames.contains (moduleName ++ `original_conclusion) do
      throwError "Missing authored exports in current inventory"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
        throwError "Current module TYPE contains a placeholder {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
          throwError "Current module VALUE contains a placeholder {declaration}"
      else
        match info with
        | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
        | _ => throwError "Missing mandatory current stored value {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .inductInfo _ => "intrinsic_inductive"
        | .ctorInfo _ => "intrinsic_constructor"
        | .recInfo _ => "intrinsic_recursor"
        | _ => "other"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
