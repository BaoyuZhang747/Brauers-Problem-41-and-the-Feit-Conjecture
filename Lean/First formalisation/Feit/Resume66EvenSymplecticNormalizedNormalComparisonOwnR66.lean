import Feit.AxiomGate
import Feit.EvenSymplecticNormalizedNormalComparisonR66

/-! Strict stored audit of the SAME-u original normal-product comparison.
The actual positive-image and constant-product structural domains, original hDL
and precise hBDR are exposed. No arbitrary Input or hComparison is accepted.
Every private/generated stored value is mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenSymplecticNormalizedNormalComparisonR66
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison
feit_report_type Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison
#print Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison

run_cmd do
  liftTermElabM do
    let target := `Feit.EvenSymplecticNormalizedNormalComparisonR66.original_normal_product_comparison
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing stored selected body {target}"
    for dependency in #[
        ``Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection,
        ``Feit.EvenSymplecticNormalizedOrdinaryKernelR66.ordinary_kernel_and_operator_transport,
        ``Feit.HomogeneousSkewLangProductR8.reductionIso,
        ``Feit.HomogeneousSkewLangTranslationR8.reduction_equivariant,
        ``Feit.HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq] do
      let retained := (Expr.find? (fun e => e.isConstOf dependency) value).isSome
      logInfo m!"FEIT_STORED_DEPENDENCY {target} {dependency}: {retained}"
      unless retained do
        throwError "Missing exact stored construction dependency {dependency} in {target}"
    let requiredInputs : Array Name := #[ `k, `G, `U, `J, `S, `eta, `M, `u, `i, `j, `F, `step, `hstep, `hEtaF, `s, `hs, `hi0, `hj0, `hi, `hj, `hft, `hqc, `haff, `hred, `hQuotient, `hOrbit, `Q0, `T0, `Q, `T, `hImage0, `hImage, `rGeom, `psiScheme, `hPositiveReturn, `Htail, `iTail, `hTailClosed, `hTailImage, `hUft, `hUqc, `hJft, `hJqc, `hTailFT, `hTailQC, `Qtail, `ss, `s0, `hss, `hs0, `vClosed, `vJClosed, `vAmbientFT, `vAmbientQC, `vAmbientAff, `vAmbientRed, `QG, `RG, `Sprod, `hProduct, `phi, `chi, `hMP, `K, `sU, `hsU, `horder, `hgen, `hpsi, `JC, `cj, `chiClosed, `chjClosed, `cft, `cqc, `caff, `cred, `CQ, `CT, `cstep, `hcstep, `hcImage, `hcPower, `hcK, `hcb, `C, `hSupport, `hIso, `ell, `R, `series, `dBDR, `hDL, `hBDR, `thetaPrime ]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`D, `Doriginal, `hKernel, `hKernelPrime, `hDLPrime, `hComparison,
              `hPairing, `hMatched, `Rprime, `hProjectedTrace, `hEquivariant,
              `geometryIso, `normalizedGeometry, `normalizedAction,
              `Xconstant, `Aconstant, `normalProductActual].contains n then
            throwError "Unexpected supplied normalized comparison/outcome binder {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {target} {n}: {t}"
            if requiredInputs.contains n then
              logInfo m!"FEIT_STORED_CITED_INPUT {target} {n}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2.push n)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {target} {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          let proposition ← isProp e
          logInfo m!"FEIT_RESULT_KIND {target} isProp={proposition}"
          unless proposition && e.getAppFn.isConstOf ``Eq do
            throwError "Expected the actual universal normal-product contraction equality"
          for expected in #[``Eq, ``Feit.ClassicalCompactSupportInterfaceR8.eulerTrace,
              ``Feit.FiniteBimoduleContractionR8.contract,
              ``Feit.HomogeneousLangGeometryR8.geometry,
              ``Feit.HomogeneousLangFiberProductActionR8.action,
              ``Feit.VirtualDiagonalCentralizer.normalProductInclusion,
              ``MulAut.conj, ``MulEquiv.subgroupMap,
              ``Feit.Irr.closureValue] do
            unless (Expr.find? (fun t => t.isConstOf expected) e).isSome do
              throwError "Missing exact actual-kernel/result constructor {expected}"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one original/structural domain {target} {n}"
    unless foundContexts.isEmpty do
      throwError "Unexpected stored outer let census for {target}"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} lets; {foundInputs.size} forall binders; {requiredInputs.size} named domains; all original/structural inputs retained"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenSymplecticNormalizedNormalComparisonR66] do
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
