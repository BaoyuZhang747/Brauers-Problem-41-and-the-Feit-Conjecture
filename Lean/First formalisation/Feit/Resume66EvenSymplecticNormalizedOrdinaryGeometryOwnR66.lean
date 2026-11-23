import Feit.AxiomGate
import Feit.EvenSymplecticNormalizedOrdinaryGeometryR66

/-! Strict first-own of the SAME-witness ordinary geometry/action constructor.
Nine stored exports: three DATA and six proofs, six direct controls.
Every actual outer binder/let/result is reported without reducing stored lets;
all private/generated module values remain in the mandatory unfiltered inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenSymplecticNormalizedOrdinaryGeometryR66
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift
feit_report_type Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates
#print Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates

-- Nonreducing outer telescope: proof-only inputs, actual let contexts and
-- final result are all retained. Counts are observed, never assumed from source.
run_cmd do
  liftTermElabM do
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Nat × Nat) := do
      match fuel with
      | 0 => throwError "Telescope traversal exceeded its 128-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
            let counts ← visit fuel (body.instantiate1 x)
            return (counts.1 + 1, counts.2)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_TELESCOPE_CONTEXT {n} : {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let counts ← visit fuel (body.instantiate1 x)
            return (counts.1, counts.2 + 1)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          return (0, 0)
    for declaration in #[
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.imageAction,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryGeometry,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift,
      `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates] do
      let info ← getConstInfo declaration
      let expectedProp := #[`Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.inner_commutes, `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.normalized_step, `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.lower_normalizes, `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.image_normalizes, `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_on_lift, `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66.ordinaryAction_coordinates].contains declaration
      let actualProp ← isProp info.type
      unless actualProp == expectedProp do
        throwError "Selected declaration DATA/Prop mismatch: {declaration}"
      logInfo m!"FEIT_SELECTED_KIND {declaration} isProp={actualProp}"
      withOptions (fun options => options.setBool `pp.explicit false) do
        logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
        let (binders, contexts) ← visit 128 info.type
        logInfo m!"FEIT_TELESCOPE_COUNTS {declaration} binders={binders} contexts={contexts}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenSymplecticNormalizedOrdinaryGeometryR66
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
