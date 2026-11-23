import Lean

/-!
# Auditing completed Feit declarations

The accepted kernel-axiom boundary is propositional extensionality, classical
choice and quotient soundness. This gate inspects transitive logical dependencies;
it does not prove the truth, independence or joint consistency of local hypotheses.

The second gate is only a necessary check against a direct conclusion hypothesis.
It cannot detect a logically equivalent premise or a conclusion inside a record.
Statement fidelity and all external mathematical inputs are reviewed separately.
-/

open Lean Meta Elab Command

/-- Reject any transitive axiom dependency outside the benchmark's allowlist. -/
elab "feit_assert_only_standard_axioms " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  let dependencies ← Lean.collectAxioms declaration
  let mut rejected : Array Name := #[]
  for dependency in dependencies do
    if dependency != ``propext && dependency != ``Classical.choice &&
        dependency != ``Quot.sound then
      rejected := rejected.push dependency
  unless rejected.isEmpty do
    throwError "Feit axiom audit rejected {declaration}: {rejected}"
  logInfo m!"FEIT_AXIOMS_PASS {declaration}: {dependencies}"

/-- Check every serialized declaration of a named imported project module. -/
elab "feit_assert_module_axioms " target:ident : command => do
  let environment ← getEnv
  let moduleName := target.getId
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Feit module audit cannot find imported module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Feit module audit cannot read module {moduleName}"
  if moduleData.constNames.isEmpty then
    throwError "Feit module audit found no declarations in {moduleName}"
  for declaration in moduleData.constNames do
    let dependencies ← Lean.collectAxioms declaration
    for dependency in dependencies do
      unless dependency == ``propext || dependency == ``Classical.choice ||
          dependency == ``Quot.sound do
        throwError "Feit module audit rejected {moduleName}.{declaration}: {dependency}"
  logInfo m!"FEIT_MODULE_AXIOMS_PASS {moduleName}: {moduleData.constNames.size} declarations"

/-- An API-probe module may contain only check/print commands. Verify that it
really contributes no declarations instead of silently exempting a module. -/
elab "feit_assert_module_has_no_declarations " target:ident : command => do
  let environment ← getEnv
  let moduleName := target.getId
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Feit empty-module audit cannot find imported module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Feit empty-module audit cannot read module {moduleName}"
  unless moduleData.constNames.isEmpty do
    throwError "Feit empty-module audit found {moduleData.constNames.size} declarations in {moduleName}"
  logInfo m!"FEIT_EMPTY_MODULE_PASS {moduleName}: 0 declarations"

/-- Reject a leading hypothesis definitionally equal to the final conclusion. -/
elab "feit_assert_no_direct_conclusion_hypothesis " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun hypotheses conclusion => do
      for hypothesis in hypotheses do
        let hypothesisType ← inferType hypothesis
        if ← isDefEq hypothesisType conclusion then
          throwError "Feit direct-conclusion audit rejected {declaration}: {hypothesisType}"
  logInfo m!"FEIT_NO_DIRECT_CONCLUSION_PASS {declaration}"

/-- Print the actual elaborated type, including implicit and instance parameters. -/
elab "feit_report_type " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => options.setBool `pp.explicit true) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
