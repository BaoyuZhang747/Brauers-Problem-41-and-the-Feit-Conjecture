import Feit.AxiomGate
import Feit.E6OriginalPrimeImageDomainR67

/-! Strict own of the original E6 model/image deduction. The nonreducing
traversal exposes 56 expected original/cited domains and nine constructed
base-change/map contexts. The SAME image, literal v2, actual representative,
prime certificate and eleven output clauses remain individually visible.
Expected counts are checked against actual serialized output, not inferred
from a generic wrapper or passed dependency. All module declarations are audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let declaration := `Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing original E6 stored value"
  let axioms ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
      !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
      !value.hasMVar && !value.hasFVar do
    throwError "Original E6 serialized placeholder/meta/free variable"

feit_assert_module_axioms Feit.E6OriginalPrimeImageDomainR67
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
feit_report_type Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
#print Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain

run_cmd do
  liftTermElabM do
    let declaration := `Feit.E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      for h in hypotheses do
        let ty ← inferType h
        logInfo m!"FEIT_TELESCOPE_BINDER {h}: {ty}"
      logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"
    let required : Array Name := #[`BC, `B, `T, `BG, `jB, `C, `jBG, `FBG, `m]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Original E6 traversal exceeded 128 nodes"
      | fuel+1 =>
        match e with
        | .forallE n ty body bi =>
          if #[`hDomain, `hPrime, `hPrimeBG, `hBimage, `hBGPsi, `hBGF, `psiBG,
              `hPositive, `hRestricted, `hIterate, `hEquivariant].contains n || required.contains n then
            throwError "Unexpected supplied original outcome {n}"
          if ty.getAppFn.isConstOf `Feit.FiniteModelSteinbergR11.Domain then
            throwError "A desired Domain is supplied as a premise"
          withLocalDecl n bi ty fun x => do
            logInfo m!"FEIT_E6_IMAGE_ORIGINAL_BINDER {n}: {ty}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1,result.2+1)
        | .letE n ty value body nondep =>
          unless required.contains n do
            throwError "Unexpected original model context {n}"
          if n == `BC then
            unless value.getAppFn.isConstOf (Lean.mkPrivateNameCore
              `Feit.E6OriginalPrimeImageDomainR67
              `Feit.E6OriginalPrimeImageDomainR67.primeBaseChange) do
              throwError "Expected the actual standard-prime base change"
          if n == `C then
            unless value.isLambda do
              throwError "Expected the literal original cocharacter map family"
          if n == `m then
            unless value.getAppFn.isFVar && value.getAppArgs.size == 2 do
              throwError "Expected constructed original multiplication specialization"
            let provider ← getFVarLocalDecl value.getAppFn
            unless provider.userName == `multiplication &&
                value.getAppArgs[0]!.isConstOf `Feit.E6TwistedAntiOriginalCoordinatesR52.v2 &&
                value.getAppArgs[1]!.isConstOf (Lean.mkPrivateNameCore
                  `Feit.E6OriginalPrimeImageDomainR67
                  `Feit.E6OriginalPrimeImageDomainR67.original_v2_zero_pairings) do
              throwError "Actual multiplication is not derived at literal v2 from cached pairings"
          logInfo m!"FEIT_E6_IMAGE_ORIGINAL_CONTEXT {n}: {ty} := {value}"
          withLetDecl n ty value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n,result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_E6_IMAGE_ORIGINAL_CONCLUSION {e}"
          unless e.getAppFn.isConstOf ``Exists && e.getAppArgs.size == 2 do
            throwError "Expected constructed psiBG as output"
          match e.getAppArgs[1]! with
          | .lam n ty body bi =>
            withLocalDecl n bi ty fun psiBG => do
              logInfo m!"FEIT_E6_IMAGE_RESTRICTED_END {n}: {ty}"
              let mut result := body.instantiate1 psiBG
              for index in [:10] do
                unless result.getAppFn.isConstOf ``And && result.getAppArgs.size == 2 do
                  throwError "Expected all eleven original image/prime/positive conclusions"
                let clause := result.getAppArgs[0]!
                if index == 1 || index == 9 then
                  unless clause.getAppFn.isConstOf `Feit.FiniteModelSteinbergR11.Domain do
                    throwError "Expected derived prime/positive Domain in output"
                else
                  unless clause.getAppFn.isConstOf ``Eq do
                    throwError "Expected literal original map/point/certificate identity"
                logInfo m!"FEIT_E6_IMAGE_RESULT {index}: {clause}"
                result := result.getAppArgs[1]!
              unless result.getAppFn.isConstOf ``Eq do
                throwError "Expected final same-image iterated inclusion square"
              logInfo m!"FEIT_E6_IMAGE_RESULT 10: {result}"
          | _ => throwError "Expected actual endomorphism existential lambda"
          return (#[],0)
    let (contexts,count) ← visit 128 info.type
    unless count == 56 && contexts.size == 9 do
      throwError "Expected56 original domains and9 constructed model/map lets"
    for n in required do
      unless (contexts.filter (· == n)).size == 1 do
        throwError "Missing or repeated original value context {n}"
    logInfo m!"FEIT_E6_IMAGE_CONTEXT_PASS {count} foralls; {contexts.size} constructed lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6OriginalPrimeImageDomainR67
  let some index := environment.getModuleIdx? moduleName
    | throwError "Missing E6 original module"
  let some moduleData := environment.header.moduleData[index.toNat]?
    | throwError "Missing E6 original module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module type placeholder/meta/free variable {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module value placeholder/meta/free variable {declaration}"
      logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
        logInfo m!"FEIT_INTRINSIC_TYPE_ONLY {declaration}"
      | _ => throwError "Missing complete module value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
