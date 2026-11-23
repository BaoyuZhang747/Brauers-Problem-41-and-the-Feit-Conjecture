import Feit.AxiomGate
import Feit.ReeFullGeneratorFieldRecognitionTransportR63

/-! Strict first-own of full-generator FieldRecognition conjugation transport.
All nine public values are selected; three are data and six are theorems.
The source recognition A is an intended input. The non-Prop target recognition,
full automorphism equivalence and all four constructed fields remain visible. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv_val, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_inl, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_generator, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_inl, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_generator, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.automorphismCongr_conj, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeFullGeneratorFieldRecognitionTransportR63
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_inl
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_generator
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_inl
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_generator
feit_assert_no_direct_conclusion_hypothesis Feit.ReeFullGeneratorFieldRecognitionTransportR63.automorphismCongr_conj
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv_val
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv_val
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_inl
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_inl
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_generator
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_generator
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_inl
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_inl
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_generator
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_generator
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.automorphismCongr_conj
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.automorphismCongr_conj
feit_report_type Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition
#print Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition

/-! Imported structure diagnostics: these are type-only diagnostics, not
additional stored selections or an exemption from the target inventory. -/
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition.mk
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition.order
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition.equivalence
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition.normal_value
#check Feit.G2OriginalIsolatedOddR29.FieldRecognition.generator_value

/-! Nonreducing individual telescopes expose every domain and final result.
The three data selections must stay non-Prop; the six theorem results stay Prop.
Source A is deliberately allowed and displayed, not rejected as a target outcome. -/
run_cmd do
  liftTermElabM do
    let dataNames : Array Name := #[`Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition]
    for target in #[`Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.cyclicEquiv_val, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_inl, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_generator, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_inl, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.ambientEquiv_symm_generator, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.automorphismCongr_conj, `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition] do
      let info ← getConstInfo target
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Transport telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_TRANSPORT_BINDER {target} {n}: {t}"
              if target == `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition && n == `A then
                unless t.getAppFn.isConstOf ``Feit.G2OriginalIsolatedOddR29.FieldRecognition do
                  throwError "Expected the intended source FieldRecognition input A"
                logInfo "FEIT_RECOGNITION_SOURCE_INPUT A: intended source recognition, not target outcome"
              let names ← visit fuel (body.instantiate1 x)
              return names.push n
          | .letE n t value body nondep =>
            logInfo m!"FEIT_TRANSPORT_CONTEXT {target} {n}: {t} := {value}"
            withLetDecl n t value (nondep := nondep) fun x =>
              visit fuel (body.instantiate1 x)
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_TRANSPORT_RESULT {target}: {e}"
            let proposition ← isProp e
            if dataNames.contains target then
              if proposition then throwError "Expected non-Prop transport data {target}"
            else
              unless proposition do throwError "Expected theorem proposition {target}"
            logInfo m!"FEIT_TRANSPORT_KIND {target} isProp={proposition}"
            if target == `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition then
              unless e.getAppFn.isConstOf ``Feit.G2OriginalIsolatedOddR29.FieldRecognition do
                throwError "Main result lost the full FieldRecognition structure"
              let retainsConjugation := (Expr.find?
                (fun a => a.isConstOf ``MulAut.congr) e).isSome
              unless retainsConjugation do
                throwError "Main result lost the full automorphism-conjugation endpoint"
              logInfo "FEIT_FULL_RECOGNITION_RESULT: FieldRecognition; isProp=false; conjugation retained"
            return #[]
      let found ← visit 256 info.type
      if target == `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition then
        for n in #[`S, `e, `phi, `f, `A] do
          unless (found.filter (· == n)).size == 1 do
            throwError "Main recognition must retain exactly one original domain {n}"
      logInfo m!"FEIT_TRANSPORT_TELESCOPE_PASS {target}: {found.size} forall binders"

/-! The full main stored constructor is inspected without reducing imported
proofs. Its four fields are displayed under the same actual lambda inputs. -/
set_option pp.proofs true in
run_cmd do
  liftTermElabM do
    let target := `Feit.ReeFullGeneratorFieldRecognitionTransportR63.conjugateRecognition
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing main recognition value"
    let .ctorInfo ctor ← getConstInfo ``Feit.G2OriginalIsolatedOddR29.FieldRecognition.mk
      | throwError "Missing FieldRecognition constructor metadata"
    unless ctor.numFields == 4 do
      throwError "FieldRecognition field count changed"
    let rec visit (fuel : Nat) (body : Expr) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Recognition value traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match body with
        | .lam n t b bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_RECOGNITION_VALUE_BINDER {n}: {t}"
            visit fuel (b.instantiate1 x)
        | .letE n t v b nondep =>
          logInfo m!"FEIT_RECOGNITION_VALUE_CONTEXT {n}: {t} := {v}"
          withLetDecl n t v (nondep := nondep) fun x => visit fuel (b.instantiate1 x)
        | .mdata _ b => visit fuel b
        | _ =>
          unless body.getAppFn.isConstOf ``Feit.G2OriginalIsolatedOddR29.FieldRecognition.mk do
            throwError "Main value must retain the actual full recognition constructor"
          let args := body.getAppArgs
          unless args.size == ctor.numParams + ctor.numFields do
            throwError "Recognition constructor argument count changed"
          let fields : Array Name := #[`order, `equivalence, `normal_value, `generator_value]
          for i in [:fields.size] do
            let v := args[ctor.numParams + i]!
            logInfo m!"FEIT_RECOGNITION_FIELD {fields[i]!}: {v}"
          logInfo "FEIT_RECOGNITION_FOUR_FIELDS_PASS: order/equivalence/normal_value/generator_value"
    visit 256 value

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeFullGeneratorFieldRecognitionTransportR63] do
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

