import Feit.AxiomGate
import Feit.OddDOriginalRepeatedConstructedFrobeniusR67

/-! Strict audit of the original fully constructed Frobenius component input.
Derived matrix and quotient maps and all three covariance proofs must occupy
the literal original component map arguments. All model/primitive dictionaries,
full stored inventory and omission/source-output qualifications are retained. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRepeatedConstructedFrobeniusR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
feit_report_type Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
#print Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input] do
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
    let target := `Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
    let info ← getConstInfo target
    let required : Array Name := #[`K, `s, `t, `lengths, `J, `X, `B, `reduce, `embed,
      `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `Spin, `spinGeometry,
      `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `coverLaw, `S,
      `alpha, `beta, `hfaith, `eAdj, `hAdj, `R, `unitGeometry, `torusGeometry,
      `spinTorusGeometry, `regularAmbientGeometry, `regularCentralizerGeometry,
      `targetGeometry, `connectedLaws, `componentLaws, `C, `ambientGeometry,
      `factorGeometry, `productGeometry, `soGeometry, `G, `imageLaw, `T, `sigma, `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal]
    let normalRequired := required.filter (fun n => !#[`hfaith, `sigma, `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal].contains n)
    let forbidden : Array Name := #[`pc, `hcard, `htotal, `hfixed, `hkernel, `FSO, `hfield,
      `hcentralizer_onto, `hregular_onto, `hequiv, `hConnectedKernel, `hMatched,
      `hC0, `hcomponent, `hNormal, `componentPresentation, `FAdj, `FReg, `hSO, `hReg]
    let getInput (inputs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      for (m,x) in inputs do
        if m == n then return x
      throwError "Missing stored original input {n}"
    let exactPartialNamed (inputs : Array (Name × Expr)) (e : Expr)
        (head : Name) (remaining : Nat) (names : Array Name) : MetaM Unit := do
      unless e.getAppFn'.isConstOf head do throwError "Wrong constructed provider head {head}: {e}"
      let args := e.getAppArgs
      let ci ← getConstInfo head
      forallTelescope ci.type fun xs _ => do
        unless args.size + remaining == xs.size do throwError "Wrong provider partial arity {head}"
        let mut seen : Array Name := #[]
        for i in [:args.size] do
          let d ← xs[i]!.fvarId!.getDecl
          if names.contains d.userName then
            unless args[i]! == (← getInput inputs d.userName) do
              throwError "Provider changed original position {head}.{d.userName}"
            seen := seen.push d.userName
        for n in names do
          unless (seen.filter (· == n)).size == 1 do throwError "Missing exact provider position {head}.{n}"
      logInfo m!"FEIT_CONSTRUCTED_ORIGINAL_PROVIDER {head}: {e}"
    let sameComponent (e A geometry : Expr) : MetaM Unit := do
      let args := e.getAppArgs
      unless args.size > 0 && args.back! == geometry do
        throwError "Wrong actual identity-component geometry {e}"
      let fn := e.getAppFn'
      if fn.isConstOf `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component then
        unless args.contains A do throwError "Wrong algebraic interpretation language"
      else
        match fn with
        | .proj n i body =>
          unless n == `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage && body == A do
            throwError "Wrong component projection body"
          let some si := Lean.getStructureInfo? (← getEnv) n | throwError "Missing component metadata"
          unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component do
            throwError "Wrong algebraic language projection"
        | _ => throwError "Expected actual algebraic component projection"
    let checkNormal (inputs : Array (Name × Expr)) (value : Expr) : MetaM Unit := do
      unless value.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal do
        throwError "Source Normal instance is not the derived original theorem"
      let ty ← inferType value
      unless ty.getAppFn'.isConstOf `Subgroup.Normal do throwError "Wrong Normal type"
      sameComponent ty.getAppArgs.back! (← getInput inputs `A)
        (← getInput inputs `regularCentralizerGeometry)
      let args := value.getAppArgs
      unless args.size == 51 do throwError "Derived source Normal application has wrong argument count"
      for n in normalRequired do
        let expected ← getInput inputs n
        unless (args.filter (· == expected)).size == 1 do
          throwError "Derived source Normal changed original input {n}"
      logInfo m!"FEIT_STORED_DERIVED_NORMAL_VALUE {target}: {ty} := {value}"
    let checkRegularCarrier (inputs : Array (Name × Expr)) (points : Expr) : MetaM Unit := do
      let pa := points.getAppArgs
      unless points.getAppFn'.isConstOf `Subtype && pa.size == 2 do
        throwError "Expected literal regular-centralizer subtype"
      let subgroup ← match pa[1]! with
        | .lam _ _ membership _ => do
          let ma := membership.getAppArgs
          unless membership.getAppFn'.isConstOf `Membership.mem && ma.size == 5 &&
              ma[2]!.getAppFn'.isConstOf `SetLike.instMembership && ma[4]! == .bvar 0 do
            throwError "Wrong regular-centralizer carrier predicate"
          pure ma[3]!
        | _ => throwError "Expected explicit SetLike carrier predicate"
      unless subgroup.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularCentralizerR67.RegularCentralizer &&
          subgroup.getAppArgs.size == 7 do
        throwError "Wrong original regular centralizer subgroup"
      for n in #[`K, `Spin, `alpha, `beta, `uSpin] do
        unless subgroup.getAppArgs.contains (← getInput inputs n) do
          throwError "Regular centralizer changed original input {n}"
    let checkNormalOccurrences (inputs : Array (Name × Expr)) (root : Expr) : MetaM Unit := do
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut fuel := 16384
      let mut count : Nat := 0
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Normal-instance scan exceeded16384 nodes"
          fuel := fuel - 1
          seen := seen.insert key
          if e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal && e.getAppArgs.size == 51 then
            checkNormal inputs e
            count := count + 1
          else
            match e with
            | .app f a => pending := f :: a :: pending
            | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
            | .letE _ t v body _ => pending := t :: v :: body :: pending
            | .mdata _ body | .proj _ _ body => pending := body :: pending
            | _ => pure ()
      unless count > 0 do throwError "Missing actual derived Normal instance in witness type"
      logInfo m!"FEIT_FROBENIUS_NORMAL_OCCURRENCES {target}: {count}"
    let rec visit (fuel : Nat) (e : Expr) (inputs : Array (Name × Expr)) (lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original Frobenius telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Supplied original outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            visit fuel (body.instantiate1 x) (inputs.push (n,x)) lets
        | .mdata _ body => visit fuel body inputs lets
        | .letE _ _ value body _ =>
          if lets >= 1 then throwError "Unexpected extra Normal proof let"
          checkNormal inputs value
          visit fuel (body.instantiate1 value) inputs (lets+1)
        | _ =>
          unless inputs.size == 63 do throwError "Expected63 original inputs, got{inputs.size}"
          for n in required do
            unless (inputs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected one original input {n}"
          for n in #[`hpi, `hterminal] do
            let ty ← inferType (← getInput inputs n)
            unless ty.isForall do throwError "Primitive covariance must quantify actual points: {n}"
            logInfo m!"FEIT_FROBENIUS_PRIMITIVE_INPUT {n}: {ty}"
          let ea := e.getAppArgs
          unless e.getAppFn'.isConstOf `Exists && ea.size == 2 do
            throwError "Expected constructed pc"
          let homType := ea[0]!
          let ha := homType.getAppArgs
          unless homType.getAppFn'.isConstOf `MonoidHom && ha.size == 4 do
            throwError "Witness is not a literal monoid hom"
          let quotient := ha[1]!
          let qa := quotient.getAppArgs
          unless quotient.getAppFn'.isConstOf `HasQuotient.Quotient && qa.size == 4 do
            throwError "Witness codomain is not actual component quotient"
          sameComponent qa.back! (← getInput inputs `A) (← getInput inputs `regularCentralizerGeometry)
          checkRegularCarrier inputs qa[0]!
          checkNormalOccurrences inputs homType
          match ea[1]! with
          | .lam n ty body bi =>
            withLocalDecl n bi ty fun pc => do
              let result := body.instantiate1 pc
              let ra := result.getAppArgs
              unless result.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput && ra.size == 6 && ra[4]! == pc && ra[2]! == quotient do
                throwError "Conclusion is not complete OriginalComponentInput for SAME constructed pc/quotient"
              let F := ra[5]!
              let fa := F.getAppArgs
              unless F.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedFrobeniusR67.originalRegularComponentFrobenius && fa.size == 58 do
                throwError "Conclusion uses another component Frobenius"
              for n in required.filter (fun n => !#[`hfaith, `FC, `U, `radicalLaws, `M, `FS, `hFS, `huSpin, `hpi, `FT, `hterminal].contains n) do
                let expected ← getInput inputs n
                unless (fa.filter (· == expected)).size == 1 do
                  throwError "Induced Frobenius changes original input {n}"
              let constructed := fa.filter (fun e => e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO && e.getAppArgs.size == 10)
              unless constructed.size == 1 do throwError "Expected exactly one constructed matrix Frobenius argument"
              let fargs := constructed[0]!.getAppArgs
              for (j,n) in #[(0,`K),(5,`J),(6,`X),(7,`sigma),(8,`FC)] do
                unless fargs[j]! == (← getInput inputs n) do throwError "Constructed matrix Frobenius changed slot{j}/{n}"
              let M ← getInput inputs `M
              let mty ← inferType M
              let ma := mty.getAppArgs
              unless mty.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && ma.size == 15 do
                throwError "Wrong actual canonical-reduction dictionary"
              for (j,n) in #[(0,`K),(3,`s),(4,`t),(5,`lengths),(6,`J),(7,`X),(8,`B),(9,`reduce),(10,`sigma),(11,`FC),(12,`A),(13,`U),(14,`ambientGeometry)] do
                unless ma[j]! == (← getInput inputs n) do throwError "Canonical dictionary changed slot{j}/{n}"
              let fieldProof := fargs[9]!
              if fieldProof.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix then
                unless fieldProof.getAppArgs.back! == M do throwError "Wrong canonical dictionary matrix proof"
              else
                match fieldProof with
                | .proj n i body =>
                  unless n == `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput && body == M do
                    throwError "Wrong matrix-field projection"
                  let some si := Lean.getStructureInfo? (← getEnv) n | throwError "Missing dictionary metadata"
                  unless si.getProjFn? i == some `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput.field_matrix do
                    throwError "Wrong matrix-field projection index"
                | _ => throwError "Expected same canonical dictionary matrix-field proof"
              let covariance := fa.filter (fun e => e.getAppFn'.isConstOf `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius && e.getAppArgs.size == 19)
              unless covariance.size == 1 do throwError "Expected exactly one derived multiplicity covariance argument"
              let ca := covariance[0]!.getAppArgs
              for (j,n) in #[(0,`K),(3,`s),(4,`t),(5,`lengths),(6,`J),(7,`X),(8,`B),(9,`reduce),(10,`embed),(11,`L),(12,`sigma),(13,`FC),(14,`A),(15,`U),(16,`ambientGeometry),(17,`radicalLaws),(18,`M)] do
                unless ca[j]! == (← getInput inputs n) do throwError "Derived covariance changed slot{j}/{n}"
              for (head,remaining,names) in #[
                (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius, 0,
                  #[`Spin, `eAdj, `FS, `hFS, `uSpin, `huSpin]),
                (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius, 0,
                  #[`K, `Spin, `alpha, `beta, `FS, `hFS, `FT, `hterminal, `uSpin, `huSpin]),
                (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square, 1,
                  #[`K, `Spin, `s, `t, `lengths, `J, `X, `B, `reduce, `embed, `L, `bits, `D, `h2, `hodd, `uSO, `hu, `hX, `A, `P, `spinGeometry, `ambientSOGeometry, `adjointGeometry, `piSO, `uSpin, `S, `eAdj, `hAdj, `sigma, `FC, `U, `ambientGeometry, `M, `FS, `hFS, `huSpin, `hpi]),
                (`Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection, 1,
                  #[`K, `Spin, `alpha, `beta, `eAdj, `FS, `hFS, `FT, `hterminal, `uSpin, `huSpin])
              ] do
                let hits := fa.filter (fun e => e.getAppFn'.isConstOf head)
                unless hits.size == 1 do throwError "Expected one exact constructed provider {head}"
                exactPartialNamed inputs hits[0]! head remaining names
                if remaining == 1 then
                  let proofType ← inferType hits[0]!
                  forallTelescope proofType fun ys equality => do
                    unless ys.size == 1 && equality.getAppFn'.isConstOf `Eq && equality.getAppArgs.size == 3 do
                      throwError "Expected actual one-point square proof TYPE"
                    let homApp (e : Expr) : MetaM (Expr × Expr) := do
                      let args := e.getAppArgs
                      unless e.getAppFn'.isConstOf `DFunLike.coe && args.size >= 2 do
                        throwError "Expected literal proof-TYPE hom application"
                      return (args[args.size-2]!,args[args.size-1]!)
                    let (_,leftPoint) ← homApp equality.getAppArgs[1]!
                    let (leftQ,x) ← homApp leftPoint
                    let (rightQ,rightPoint) ← homApp equality.getAppArgs[2]!
                    let (_,y) ← homApp rightPoint
                    unless leftQ == rightQ && x == ys[0]! && y == ys[0]! do
                      throwError "Actual square proof TYPE changed original map/point"
                    if head == `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square then
                      exactPartialNamed inputs leftQ `Feit.OddDOriginalRepeatedProjectiveCentralizerR67.projectiveCentralizerMap 0 #[`K, `J, `X, `h2, `uSO, `hu, `hX]
                    else
                      exactPartialNamed inputs leftQ `Feit.OddDOriginalRepeatedRegularCentralizerR67.regularCentralizerMap 0 #[`K, `Spin, `alpha, `beta, `eAdj, `uSpin]
                    logInfo m!"FEIT_CONSTRUCTED_SQUARE_PROOF_TYPE {head}: {proofType}"
              logInfo m!"FEIT_CANONICAL_CONSTRUCTED_FSO {target}: {constructed[0]!}"
              logInfo m!"FEIT_CANONICAL_DERIVED_COVARIANCE {target}: {covariance[0]!}"
              logInfo m!"FEIT_CANONICAL_DICTIONARY {target}: {mty}"
              logInfo m!"FEIT_FROBENIUS_COMPONENT_INPUT_PASS {target}: {result}"
          | _ => throwError "Expected explicit constructed pc predicate"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={inputs.size}; required={required.size}; outerLets={lets}"
    visit 128 info.type #[] 0

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedConstructedFrobeniusR67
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
            if #[`Feit.OddDOriginalRepeatedRegularComponentR67.RegularComponentLanguage, `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws, `Feit.OddDOriginalRepeatedRegularComponentR67.OriginalRegularGeometry, `Feit.OddDOriginalRepeatedIdentityComponentR67.PublishedComponentLaws].contains n then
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
    let main := `Feit.OddDOriginalRepeatedConstructedFrobeniusR67.original_constructed_frobenius_component_input
    let info ← getConstInfo main
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored original main body"
    let types ← constants s!"{main}:TYPE" info.type
    let values ← constants s!"{main}:VALUE" value main
    let requiredType : Array Name := #[`Feit.OddDOriginalRepeatedTaylorProjectorR67.OriginalComponentInput,
      `Feit.OddDOriginalRepeatedTaylorProjectorR67.evenSigns,
      `Feit.OddDOriginalRepeatedRegularComponentR67.original_regular_component_normal,
      `Feit.OddDOriginalRepeatedFrobeniusR67.originalRegularComponentFrobenius,
      `Feit.OddDOriginalRepeatedReductionFrobeniusR67.original_multiplicity_frobenius,
      `Feit.OddDOriginalRepeatedReductionFrobeniusR67.matrixFrobeniusSO,
      `Feit.OddDOriginalRepeatedReductionFrobeniusR67.OriginalRationalTensorInput,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection]
    let requiredValue : Array Name := #[`Feit.OddDOriginalRepeatedCanonicalFrobeniusR67.original_canonical_frobenius_component_input,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.adjointCentralizerFrobenius,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.original_natural_frobenius_square,
      `Feit.OddDOriginalRepeatedQuotientFrobeniusR67.regularCentralizerFrobenius_projection]
    for n in requiredType do
      unless types.contains n do throwError "Missing original TYPE provider {n}"
    for n in requiredValue do
      unless values.contains n do throwError "Missing original VALUE provider {n}"
    logInfo m!"FEIT_FROBENIUS_MAIN_PROVIDER_PASS {main}: type={requiredType}; value={requiredValue}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedConstructedFrobeniusR67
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
