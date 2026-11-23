import Feit.AxiomGate
import Feit.OddDOriginalY1FourFixedPacketR67

/-! Strict audit of the original CF4-fixed packet application. The complete
stored module, public contract and private exponent helper remain mandatory.
No selected character, packet preservation, exponent congruence or twist outcome
is an input. Exact canonical source clauses and their actual objects remain
visible. Full original field equality is outside this narrower conclusion. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.OddDOriginalY1FourFixedPacketR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
feit_report_type Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
#print Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet

run_cmd do
  let targets := #[
    `Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet,
    Lean.mkPrivateNameCore `Feit.OddDOriginalY1FourFixedPacketR67
      `Feit.OddDOriginalY1FourFixedPacketR67.four_fixed_power_data]
  for declaration in targets do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected stored value {declaration}"
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Invalid stored expression {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved axiom {ax} in {declaration}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"
    liftTermElabM do
      logInfo m!"FEIT_STORED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_STORED_BODY {declaration}: {value}"
      forallTelescope info.type fun hypotheses conclusion => do
        for hypothesis in hypotheses do
          logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis}: {← inferType hypothesis}"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
    let info ← getConstInfo target
    let required : Array Name := #[`G, `D, `Dtilde, `N, `Ftilde, `q, `s, `hs4,
      `sTilde, `hqs, `hFsTilde, `R, `hR, `O, `J, `HO, `HJ, `orthogonal, `typeA,
      `hOrthogonal, `hTypeA, `cusp, `staircase, `hCuspRat, `hStaircaseRat,
      `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO,
      `hCoefficientJ, `hCoefficientTuple, `lineEquiv, `character, `hG, `hN,
      `hcomplex, `hSV, `hCentral, `rho, `hrho, `sigma, `hfour]
    let forbidden : Array Name := #[`hpacket, `hPacket, `hseparate, `hfield,
      `hTwist, `htwist, `hmod, `hcop, `b, `nu, `hconj, `hcharge, `hLang,
      `hTtransport, `hTransport, `hfixedLift]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Packet telescope exceeded128nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected outcome/geometric input {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            return (← visit fuel (body.instantiate1 x)).push n
        | .letE .. => throwError "Unexpected outer packet let"
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.getAppFn.isConstOf ``Exists do throwError "Expected constructed power/kernel output"
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return #[]
    let found ← visit 128 info.type
    unless found.size == 49 do throwError "Expected49domains, found {found.size}"
    for n in required do
      unless (found.filter (· == n)).size == 1 do throwError "Missing/duplicate original binder {n}"
    logInfo m!"FEIT_STORED_INPUT_PASS {target}: forall={found.size}; required={required.size}; outerLets=0"

run_cmd do
  liftTermElabM do
    let constants (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw packet provider scan exceeded65536nodes"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      return found
    let target := `Feit.OddDOriginalY1FourFixedPacketR67.original_four_fixed_packet
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true) | throwError "Missing main packet value"
    let found ← constants value
    let required : Array Name := #[
      Lean.mkPrivateNameCore `Feit.OddDOriginalY1FourFixedPacketR67
        `Feit.OddDOriginalY1FourFixedPacketR67.four_fixed_power_data,
      `Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed,
      `Feit.OriginalCentralTwistPacketR57.liesAbove_iff]
    for n in required do
      unless found.contains n do throwError "Missing exact cached application {n}"
    let helper ← getConstInfo required[0]!
    let some hv := helper.value? (allowOpaque := true) | throwError "Missing power helper"
    let hf ← constants hv
    for n in #[`Feit.TorusFourierCoefficientFieldR3.exists_root_power_action,
        `Feit.OddDOriginalRationalPowerR57.original_charge_exponent] do
      unless hf.contains n do throwError "Missing retained power arithmetic {n}"
    logInfo m!"FEIT_FOUR_FIXED_PACKET_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY1FourFixedPacketR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Invalid module type {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Invalid module value {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing mandatory module value {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved module axiom {ax} in {declaration}"
    logInfo m!"FEIT_MODULE_INVENTORY {declaration}: TYPE={info.type}; AXIOMS={axioms}"
  logInfo m!"FEIT_MODULE_INVENTORY_COMPLETE {moduleName}: declarations={moduleData.constNames.size}"
