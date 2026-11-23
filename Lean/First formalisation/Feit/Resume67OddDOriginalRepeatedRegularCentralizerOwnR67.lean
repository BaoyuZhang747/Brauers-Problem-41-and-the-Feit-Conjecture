import Feit.AxiomGate
import Feit.OddDOriginalRepeatedRegularCentralizerR67

/-! Strict original regular-centralizer audit. The literal external torus and
antidiagonal quotient are inspected; the actual centralizer map's onto and
kernel conclusions are derived from the retained LS law and quotient proof.
The terminal-character and adjoint dictionaries remain original applicability,
not constructions inferred from their names. All module declarations are
inventoried, and every stored type/value has all placeholder checks. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_injective,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_spin,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedRegularCentralizerR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_injective
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_injective
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_injective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_spin
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_spin
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_spin
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel
feit_report_type Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.AlgebraicTorus
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularAmbient
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.torusIntoCentralizer
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap
#print Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_injective,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_representative,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_spin,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel
    let info ← getConstInfo target
    let required : Array Name := #[`K, `Spin, `s, `t, `lengths, `J, `X, `B,
      `reduce, `embed, `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P,
      `spinGeometry, `soGeometry, `adjointGeometry, `piSO, `uSpin, `law, `S,
      `alpha, `beta, `hfaith, `eAdj, `hAdj]
    let mapRequired := required.filter fun n => !#[`hu, `hX, `law, `hfaith].contains n
    let forbidden : Array Name := #[`pc, `hcard, `htotal, `hfixed, `hkernel,
      `hcentralizer_onto, `hregular_onto, `hequiv, `hConnectedKernel, `hMatched,
      `hz, `hC0, `hcomponent, `componentPresentation, `hRegularKernel]
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Regular-centralizer telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (inputs.push (n,x))
        | .letE .. => throwError "Unexpected outer let in original regular application"
        | .mdata _ body => visit fuel body inputs
        | _ =>
          unless inputs.size == 35 do
            throwError "Unexpected original regular forall count {inputs.size}, expected35"
          for n in required do
            unless (inputs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected one original regular input {n}"
          let input (n : Name) : MetaM Expr := do
            let some p := inputs.find? (fun p => p.1 == n)
              | throwError "Missing input {n}"
            return p.2
          let homValue (e : Expr) : Expr :=
            if e.getAppFn'.isConstOf `DFunLike.coe then e.getAppArgs.back! else e
          let exactMap (e : Expr) : MetaM Unit := do
            unless e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap do
              throwError "Expected literal original regular-centralizer map"
            let args := e.getAppArgs
            unless args.size == 31 do throwError "Unexpected original map argument count {args.size}"
            for n in mapRequired do
              let x ← input n
              unless (args.filter (· == x)).size == 1 do
                throwError "Original map must use SAME input exactly once: {n}"
          let homApplication (e : Expr) : MetaM (Expr × Expr) := do
            let args := e.getAppArgs
            unless e.getAppFn'.isConstOf `DFunLike.coe && args.size >= 2 do
              throwError "Expected literal bundled hom application, got {e}"
            return (args[args.size - 2]!, args[args.size - 1]!)
          let subtypeValue (e : Expr) : MetaM Expr := do
            if e.getAppFn'.isConstOf `Subtype.val then
              return e.getAppArgs.back!
            else
              match e with
              | .proj n i body =>
                unless n == `Subtype && i == 0 do
                  throwError "Unexpected subtype projection {e}"
                return body
              | _ => throwError "Expected literal subtype value {e}"
          let splitAnd (e : Expr) : MetaM (Expr × Expr) := do
            unless e.getAppFn'.isConstOf `And && e.getAppArgs.size == 2 do
              throwError "Expected literal original conjunction"
            return (e.getAppArgs[0]!, e.getAppArgs[1]!)
          let (inj, rest) ← splitAnd e
          let (onto, rest) ← splitAnd rest
          let (kernel, representative) ← splitAnd rest
          unless inj.getAppFn'.isConstOf `Function.Injective do
            throwError "Missing actual Spin inclusion injectivity"
          let spinMap := homValue inj.getAppArgs.back!
          unless spinMap.getAppFn'.isConstOf `Feit.OddDOriginalBoundaryCoordinatesR57.spin do
            throwError "Injectivity is not for the retained literal Spin inclusion"
          let j := spinMap.getAppArgs.back!
          unless j.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap do
            throwError "Spin inclusion must use the original terminal pair"
          unless j.getAppArgs.contains (← input `alpha) && j.getAppArgs.contains (← input `beta) do
            throwError "Spin inclusion uses another terminal-character pair"
          unless onto.getAppFn'.isConstOf `Function.Surjective do
            throwError "Missing actual regular-centralizer onto clause"
          exactMap (homValue onto.getAppArgs.back!)
          unless kernel.getAppFn'.isConstOf `Eq && kernel.getAppArgs.size == 3 do
            throwError "Expected exact kernel equality"
          let lhs := kernel.getAppArgs[1]!
          let rhs := kernel.getAppArgs[2]!
          unless lhs.getAppFn'.isConstOf `MonoidHom.ker do
            throwError "Kernel clause does not use actual map kernel"
          exactMap lhs.getAppArgs.back!
          unless rhs.getAppFn'.isConstOf `MonoidHom.range do
            throwError "Kernel clause does not give literal torus range"
          let torus := rhs.getAppArgs.back!
          unless torus.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.torusIntoCentralizer do
            throwError "Kernel range is not actual algebraic torus inclusion"
          for n in #[`alpha, `beta, `uSpin] do
            unless torus.getAppArgs.contains (← input n) do
              throwError "Torus inclusion uses another original input {n}"
          match representative with
          | .forallE n t body bi =>
            let ta := t.getAppArgs
            unless t.getAppFn'.isConstOf `Subtype && ta.size == 2 do
              throwError "Representative must range over literal centralizer subtype"
            let subgroup ← match ta[1]! with
              | .lam _ _ membership _ => do
                let ma := membership.getAppArgs
                unless membership.getAppFn'.isConstOf `Membership.mem && ma.size == 5 &&
                    ma[2]!.getAppFn'.isConstOf `SetLike.instMembership && ma[4]! == .bvar 0 do
                  throwError "Wrong regular-centralizer SetLike carrier predicate"
                pure ma[3]!
              | _ => throwError "Expected explicit regular-centralizer carrier predicate"
            unless subgroup.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer &&
                subgroup.getAppArgs.size == 7 do
              throwError "Representative has another regular centralizer subgroup"
            for n in #[`K, `Spin, `alpha, `beta, `uSpin] do
              unless subgroup.getAppArgs.contains (← input n) do
                throwError "Representative centralizer changes original input {n}"
            withLocalDecl n bi t fun c => do
              let result := body.instantiate1 c
              unless result.getAppFn'.isConstOf `Eq && result.getAppArgs.size == 3 do
                throwError "Expected actual representative equality"
              let leftValue ← subtypeValue result.getAppArgs[1]!
              let (leftMap, leftPoint) ← homApplication leftValue
              exactMap leftMap
              unless leftPoint == c do throwError "Representative LHS changes the centralizer point"
              let (rightMap, rightPoint) ← homApplication result.getAppArgs[2]!
              unless rightMap.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection do
                throwError "Representative RHS must be the actual antidiagonal quotient projection"
              for n in #[`alpha, `beta, `eAdj] do
                unless rightMap.getAppArgs.contains (← input n) do
                  throwError "Representative RHS changes original input {n}"
              unless (← subtypeValue rightPoint) == c do
                throwError "Representative RHS changes the underlying point"
              logInfo m!"FEIT_REGULAR_REPRESENTATIVE_PASS {result}"
          | _ => throwError "Missing representative universal clause"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          logInfo m!"FEIT_REGULAR_MAP_KERNEL_SHAPE_PASS {target}: originalMapArgs=31; sameNamedArgs={mapRequired.size}"
          logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={inputs.size}; required={required.size}; outerLets=0"
    visit 128 info.type #[]

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedRegularCentralizerR67
        | throwError "Missing exact generated-helper module"
      let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
        | throwError "Missing exact generated-helper module data"
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
            if auxiliaryPrefix != .anonymous && n != auxiliaryPrefix && auxiliaryPrefix.isPrefixOf n then
              unless expandedHelpers.contains n do
                if expandedHelpers.size >= 128 then
                  throwError "Generated-helper scan exceeded128 names at {label}"
                unless moduleData.constNames.contains n do
                  throwError "Generated helper is outside exact target module: {n}"
                let helper ← getConstInfo n
                let some helperValue := helper.value? (allowOpaque := true)
                  | throwError "Missing stored generated-helper value {n}"
                unless !helper.type.hasSorry && !helper.type.hasSyntheticSorry &&
                    !helper.type.hasMVar && !helper.type.hasFVar &&
                    !helperValue.hasSorry && !helperValue.hasSyntheticSorry &&
                    !helperValue.hasMVar && !helperValue.hasFVar do
                  throwError "Generated helper contains a placeholder: {n}"
                expandedHelpers := expandedHelpers.push n
                pending := helperValue :: pending
                logInfo m!"FEIT_RAW_GENERATED_HELPER_VALUE {label}: {n}: {helperValue}"
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.CentralCoverLanguage, `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw, `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput].contains n then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact central-cover input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact central-cover input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_GENERATED_HELPERS {label}: {expandedHelpers}"
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    let main := `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_and_kernel
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing original main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer, `Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap, `Feit.OddDOriginalRepeatedRegularCentralizerR67.torusIntoCentralizer,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection,
      `Feit.OddDOriginalBoundaryCoordinatesR57.spin,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ProjectiveAmbient,
      `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientProjection,
      `Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput,
      `Feit.AllCharacteristicCayleyR2.cayley,
      `QuotientGroup.mk', `Subgroup.center]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective,
      `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel,
      `Feit.OddDOriginalBoundaryCoordinatesR57.spin_injective]
    for n in requiredType do
      unless types.contains n do throwError "Missing precise original interpretation input {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing derived original provider {n}"
    if types.contains `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput then
      throwError "Unexpected supplied original component presentation"
    logInfo m!"FEIT_REGULAR_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"
    for (target, required) in #[
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularAmbient, #[`Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.terminalCentreMap, `Feit.OddDOriginalRepeatedRegularCentralizerR67.AlgebraicTorus]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus, #[`QuotientGroup.mk', `MonoidHom.comp, `MonoidHom.inr,
        `Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection, #[`QuotientGroup.mk', `Subgroup.center, `MonoidHom.comp]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection, #[`QuotientGroup.lift, `MonoidHom.fst,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection, `Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative, #[`Feit.OddDOriginalDiagonalQuotientR57.antidiagonal,
        `QuotientGroup.eq_one_iff]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel, #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.adjointProjection_eq_one,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.central_representative, `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus,
        `QuotientGroup.mk'_surjective]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.torusIntoCentralizer, #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus, `Feit.OddDOriginalRepeatedRegularCentralizerR67.algebraicTorus_central]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel, #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_kernel,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularProjection_torus]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.originalRegularCentralizerMap, #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap,
        `Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square,
        `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.ambientProjection]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.original_adjoint_unipotent_square,
        #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.lift_eq]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_surjective,
        #[`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.PublishedCentralCoverLaw.centralizer_image,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.simple_sc,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_SO_onto,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_adjoint_regular,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.spin_to_adjoint_central,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.unipotent,
          `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.OriginalSpinInput.lift_eq,
          `Feit.OddDOriginalBoundaryCoordinatesR57.spin,
          `QuotientGroup.mk'_surjective]),
      (`Feit.OddDOriginalRepeatedRegularCentralizerR67.original_regular_centralizer_kernel, #[`Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap_kernel])] do
      let provider ← getConstInfo target
      let some body := provider.value? (allowOpaque := true) | throwError "Missing provider {target}"
      let found ← constants s!"{target}:VALUE" body target
      for n in required do
        unless found.contains n do throwError "Missing exact derived provider {n} in {target}"
      logInfo m!"FEIT_REGULAR_FRAGMENT_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedRegularCentralizerR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing mandatory stored value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
