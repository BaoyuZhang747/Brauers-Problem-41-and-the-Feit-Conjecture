import Feit.AxiomGate
import Feit.OddDOriginalSpinRadicalGroupR67

/-! Fresh strict universe/interface audit of the exact original group fragment.
All module values and types are checked without exclusions. Public and private
stored types/bodies and universe parameters are displayed. The original model
input remains conditional; this is no arbitrary-model population or actor claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
set_option pp.universes true

run_cmd do
  for declaration in #[`Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput,
      `Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup,
      `Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing original group value {declaration}"
    let axioms ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"
    logInfo m!"FEIT_DECLARED_UNIVERSES {declaration}: {info.levelParams}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
        !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
        !info.type.hasFVar && !value.hasFVar do
      throwError "Original group type/value contains a placeholder/free variable"

feit_assert_module_axioms Feit.OddDOriginalSpinRadicalGroupR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral
#print Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput
feit_report_type Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup
#print Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup
feit_report_type Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral
#print Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral

run_cmd do
  liftTermElabM do
    for (declaration, required, expected) in #[
      (`Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput,
        #[`Gbar, `p, `sigma], 4),
      (`Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup,
        #[`Gbar, `S, `F, `K, `lengths, `a, `ha, `hodd, `sigma, `Pbar, `Ubar,
          `piK, `piF, `r, `x, `y, `c, `h, `p], 29),
      (`Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral,
        #[`Gbar, `S, `F, `K, `lengths, `a, `ha, `hodd, `sigma, `Pbar, `Ubar,
          `piK, `piF, `r, `x, `y, `c, `h, `p, `hcentre, `htwo, `n, `hn, `hdim, `hmult], 35)
    ] do
      let info ← getConstInfo declaration
      let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
        let some entry := xs.find? (fun entry => entry.1 == n)
          | throwError "Missing actual group input {n}"
        return entry.2
      let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr))
          (levels : Array (Name × Name)) : MetaM Nat := do
        match fuel with
        | 0 => throwError "Group fragment telescope exceeded128 nodes"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`hPGroup, `hNoncentral, `hproper, `hresult, `hSurjective,
                `hRadicalEquiv, `hModel, `eta, `chi, `beta, `hcharacter].contains n then
              throwError "Unexpected supplied group/character outcome {n}"
            let mut levels := levels
            if #[`Gbar, `S, `F, `K].contains n then
              match t with
              | .sort (.succ (.param level)) =>
                unless info.levelParams.contains level do
                  throwError "Carrier level is not a declared rigid universe {n}"
                levels := levels.push (n,level)
                logInfo m!"FEIT_ACTUAL_CARRIER_UNIVERSE {declaration} {n}: {level}"
              | _ => throwError "Expected independently polymorphic Type universe for{n}, got{t}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_GROUP_BINDER {declaration} {n}: {t}"
              return (← visit fuel (body.instantiate1 x) (xs.push (n,x)) levels) + 1
          | .letE .. => throwError "Unexpected outer context in group fragment"
          | .mdata _ body => visit fuel body xs levels
          | _ =>
            for n in required do
              unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
                throwError "Expected exactly one actual group input {n}"
            let some gu := levels.find? (fun pair => pair.1 == `Gbar)
              | throwError "Missing Gbar carrier universe"
            for (n,u) in levels do
              if n != `Gbar && u == gu.2 then
                throwError "Gbar universe collapsed onto another source carrier{n}"
            if required.contains `h then
              let rootType ← mkAppM ``Feit.OddDOriginalSpinRadicalThetaR58.OriginalRootInput
                #[← get xs `lengths, ← get xs `a, ← get xs `ha, ← get xs `hodd,
                  ← get xs `sigma, ← get xs `Pbar, ← get xs `Ubar, ← get xs `piK,
                  ← get xs `piF, ← get xs `r, ← get xs `x, ← get xs `y, ← get xs `c]
              unless ← isDefEq (← inferType (← get xs `h)) rootType do
                throwError "Root input does not use the SAME original maps and carriers"
            if required.contains `hcentre then
              let centreType ← mkAppM ``Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput
                #[← get xs `p, ← get xs `sigma]
              unless ← isDefEq (← inferType (← get xs `hcentre)) centreType do
                throwError "Finite-centre input does not use SAME p and actual Frobenius"
            logInfo m!"FEIT_GROUP_CONCLUSION {declaration}: {e}"
            return 0
      let count ← visit 128 info.type #[] #[]
      unless count == expected do
        throwError "Unexpected group telescope count {declaration}: {count}, expected{expected}"
      logInfo m!"FEIT_GROUP_TELESCOPE_PASS {declaration}: forall={count}; names={required.size}; outerLets=0"

run_cmd do
  let has (e : Expr) (n : Name) : Bool := (Expr.find? (fun x => x.isConstOf n) e).isSome
  for (target, providers) in #[
    (`Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup,
      #[`Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup,
        `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap,
        `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective]),
    (`Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral,
      #[`Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup,
        `Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective,
        `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint,
        `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one])
  ] do
    let info ← getConstInfo target
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing group proof value {target}"
    for provider in providers do
      unless has value provider do throwError "Missing exact group provider{provider} in{target}"
    logInfo m!"FEIT_GROUP_PROVIDER_PASS {target}: {providers}"
  let info ← getConstInfo `Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput
  let some value := info.value? (allowOpaque := true) | throwError "Missing finite-centre predicate"
  for provider in #[`Nat.Coprime, `Nat.card, `Subgroup.center,
      `Feit.OddDOriginalSpinRadicalThetaR58.fixedSpin] do
    unless has value provider do throwError "Finite-centre predicate omits exact primitive{provider}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalSpinRadicalGroupR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing universe-general group module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing full group module inventory"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Group inventory type contains placeholder/free variable{declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Unexpected valueless declaration in this definition/theorem module{declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Group inventory value contains placeholder/free variable{declaration}"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} universes={info.levelParams}"
    logInfo m!"FEIT_INVENTORY_TYPE {declaration}: {info.type}"
    logInfo m!"FEIT_INVENTORY_VALUE {declaration}: {value}"
