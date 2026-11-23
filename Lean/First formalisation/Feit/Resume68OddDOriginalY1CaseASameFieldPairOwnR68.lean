import Feit.AxiomGate
import Feit.OddDOriginalY1CaseASameFieldPairR68

/-! Focused SAME-field Case A audit. Both complete cached parent types are
instantiated at the current original inputs. The inherited field result is
compared clause by clause, using the same existential witnesses and let value;
the new orbit is compared with the literal Case A parent's last clause after
substituting the field xi/g. No equality of independent choices is assumed.
The raw direct-provider scan has a finite bound and never unfolds constants.
Whole serialized flags, printing, axioms and unfiltered module inventory remain
mandatory. Actual counts and printer omissions are reported, not guessed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair,
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field,
      `Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected/provider value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Serialized placeholder/free variable in {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {declaration}"
    logInfo m!"FEIT_EIGHT_FLAGS {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_AXIOMS {declaration}: {axioms}"
    logInfo m!"FEIT_PROVIDER_TYPE {declaration}: {info.type}"

feit_assert_module_axioms Feit.OddDOriginalY1CaseASameFieldPairR68
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair
feit_report_type Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair
#print Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair
    let info ← getConstInfo target
    let requiredLets : Array Name := #[`selected, `Uin, `thetaN,
      `fk_P, `fk_W, `fk_k, `fk_h, `fk_g, `fk_r]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let found := xs.filter (fun p => p.1 == n)
      unless found.size == 1 do throwError "Expected exactly one original input/context {n}"
      return found[0]!.2
    -- Fresh universe metavariables are solved by full typed input checks.
    -- No serialized target expression is replaced or assigned.
    let rec applyInputs (fuel : Nat) (e : Expr) (xs : Array (Name × Expr))
        (lets : Array (Name × Expr)) (used : Array Expr) (count : Nat) :
        MetaM (Expr × Array Expr × Nat) := do
      match fuel with
      | 0 => throwError "Cached input traversal exceeded512"
      | fuel + 1 =>
        match e with
        | .forallE n ty body bi =>
          let arg ← if bi == .instImplicit then synthInstance ty else get xs n
          unless ← isDefEq (← inferType arg) ty do
            throwError "Cached input {n} has different SAME-object type"
          logInfo m!"FEIT_PARENT_INPUT {n}: {ty} := {arg}"
          applyInputs fuel (body.instantiate1 arg) xs lets (used.push arg) (count+1)
        | .letE n ty val body _ =>
          if (lets.filter (fun p => p.1 == n)).isEmpty then
            return (e, used, count)
          else
            let x ← get xs n
            unless ← isDefEq (← inferType x) ty do
              throwError "Cached constructed context {n} type differs"
            unless ← isDefEq (← get lets n) val do
              throwError "Cached constructed context {n} value differs"
            logInfo m!"FEIT_PARENT_CONTEXT {n}: {ty} := {val}"
            applyInputs fuel (body.instantiate1 x) xs lets used count
        | .mdata _ body => applyInputs fuel body xs lets used count
        | _ => return (e, used, count)
    -- Only the four literal-parent result lets are zeta-reduced here.
    let rec resultLets (fuel : Nat) (e : Expr) : MetaM Expr := do
      match fuel with
      | 0 => throwError "Literal result let bound exceeded"
      | fuel+1 =>
        match e with
        | .letE _ _ value body _ => resultLets fuel (body.instantiate1 value)
        | .mdata _ body => resultLets fuel body
        | _ => return e
    let rec checkLiteralOrbit (fuel : Nat) (e orbit : Expr)
        (fieldXi fieldG : Expr) (stage : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Literal result bound exceeded64"
      | fuel+1 =>
        if stage < 3 then
          unless e.getAppFn.isConstOf ``Exists && e.getAppArgs.size == 2 do
            throwError "Literal parent must return xi/g/packet equivalence"
          match e.getAppArgs[1]! with
          | .lam n ty body bi =>
            if stage < 2 then
              let x := if stage == 0 then fieldXi else fieldG
              unless ← isDefEq (← inferType x) ty do
                throwError "Literal parent witness type differs from SAME field xi/g"
              checkLiteralOrbit fuel (body.instantiate1 x) orbit fieldXi fieldG (stage+1)
            else
              withLocalDecl n bi ty fun packetEquiv => do
                checkLiteralOrbit fuel (body.instantiate1 packetEquiv)
                  orbit fieldXi fieldG (stage+1)
          | _ => throwError "Expected literal existential predicate"
        else if e.getAppFn.isConstOf ``And && e.getAppArgs.size == 2 then
          checkLiteralOrbit fuel e.getAppArgs[1]! orbit fieldXi fieldG stage
        else
          unless e.isForall do throwError "Expected the literal parent's final orbit clause"
          unless ← isDefEq orbit e do
            throwError "New orbit differs from exact Case A canonical formula at field g"
          logInfo m!"FEIT_EXACT_CASE_A_FIELD_ORBIT {orbit}"
          forallTelescope orbit fun ys body => do
            unless ys.size == 3 && body.getAppFn.isConstOf ``And do
              throwError "Expected d/a/positivity and class plus orbit"
            let rhs := body.getAppArgs[1]!
            unless rhs.getAppFn.isConstOf ``Exists && rhs.getAppArgs.size == 2 do
              throwError "Expected SAME N-conjugator"
            match rhs.getAppArgs[1]! with
            | .lam n ty b bi =>
              let xiType ← inferType fieldXi
              unless xiType.getAppFn.isConstOf ``Feit.Irr do throwError "xi must be Irr N"
              unless ← isDefEq ty xiType.getAppArgs[0]! do
                throwError "Orbit witness carrier is not SAME N"
              withLocalDecl n bi ty fun inner => do
                logInfo m!"FEIT_ORBIT_N_WITNESS {inner}: {ty}"
                logInfo m!"FEIT_ORBIT_EXACT_RELATION {b.instantiate1 inner}"
            | _ => throwError "Expected inner witness predicate"
    let rec compareField (fuel : Nat) (old fresh literal : Expr)
        (witnesses : Array Expr) (clauses : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Field-result comparison exceeded96"
      | fuel+1 =>
        match old, fresh with
        | .letE n t v b _, .letE n' t' v' b' nondep =>
          unless n == n' && n == `iE0 do throwError "Unexpected result context"
          unless ← isDefEq t t' do throwError "Finite inclusion context type differs"
          unless ← isDefEq v v' do throwError "Finite inclusion value differs"
          logInfo m!"FEIT_FIELD_RESULT_CONTEXT {n}: {t} := {v}"
          withLetDecl n t v (nondep := nondep) fun x => do
            compareField fuel (b.instantiate1 x) (b'.instantiate1 x) literal witnesses clauses
        | _, _ =>
          if old.getAppFn.isConstOf ``Exists && fresh.getAppFn.isConstOf ``Exists then
            unless old.getAppArgs.size == 2 && fresh.getAppArgs.size == 2 do
              throwError "Malformed field existential"
            match old.getAppArgs[1]!, fresh.getAppArgs[1]! with
            | .lam n t b bi, .lam _ t' b' bi' =>
              unless bi == bi' do throwError "Field witness binder information differs"
              unless ← isDefEq t t' do throwError "Field witness type differs"
              withLocalDecl n bi t fun x => do
                logInfo m!"FEIT_SAME_FIELD_WITNESS {witnesses.size} {x}: {t}"
                compareField fuel (b.instantiate1 x) (b'.instantiate1 x)
                  literal (witnesses.push x) clauses
            | _, _ => throwError "Expected exact field existential predicates"
          else if old.getAppFn.isConstOf ``And && old.getAppArgs.size == 2 then
            unless fresh.getAppFn.isConstOf ``And && fresh.getAppArgs.size == 2 do
              throwError "An inherited field clause is missing"
            unless ← isDefEq old.getAppArgs[0]! fresh.getAppArgs[0]! do
              throwError "Inherited field clause {clauses} differs"
            logInfo m!"FEIT_EXACT_INHERITED_FIELD_CLAUSE {clauses}: {fresh.getAppArgs[0]!}"
            compareField fuel old.getAppArgs[1]! fresh.getAppArgs[1]!
              literal witnesses (clauses+1)
          else
            unless witnesses.size == 4 do throwError "Expected SAME xi/g/eM/beta witnesses"
            unless fresh.getAppFn.isConstOf ``And && fresh.getAppArgs.size == 2 do
              throwError "Expected exact field equality followed by one orbit clause"
            unless ← isDefEq old fresh.getAppArgs[0]! do
              throwError "Final inherited field equality differs"
            unless old.getAppFn.isConstOf ``Eq do throwError "Field parent must end in equality"
            logInfo m!"FEIT_EXACT_INHERITED_FIELD_CLAUSE {clauses}: {fresh.getAppArgs[0]!}"
            checkLiteralOrbit 64 literal fresh.getAppArgs[1]! witnesses[0]! witnesses[1]! 0
            logInfo m!"FEIT_WHOLE_FIELD_PREFIX_PASS witnesses={witnesses.size} clauses={clauses+1}"
    let rec visit (fuel : Nat) (e : Expr) (xs lets : Array (Name × Expr))
        (ordinary : Array Expr) (count : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Target outer traversal exceeded512"
      | fuel+1 =>
        match e with
        | .forallE n ty body bi =>
          if #[`hactor, `hunique, `hfield, `hpos, `beta, `eM, `xi, `g0,
              `htransport, `horbit, `hpacket, `hirr].contains n then
            throwError "Supplied original conclusion {n}"
          withLocalDecl n bi ty fun x => do
            logInfo m!"FEIT_ORIGINAL_DOMAIN {count} {n}: {ty}"
            visit fuel (body.instantiate1 x) (xs.push (n,x)) lets
              (if bi == .instImplicit then ordinary else ordinary.push x) (count+1)
        | .letE n ty value body nondep =>
          unless requiredLets.contains n do throwError "Unexpected constructed context {n}"
          if n == `selected then
            unless value.getAppFn.isConstOf
                `Feit.OddDOriginalY1CaseBSaturationR66.supportedClass do
              throwError "The selected class is not the actual Taylor constructor"
          logInfo m!"FEIT_ORIGINAL_CONTEXT {n}: {ty} := {value}"
          withLetDecl n ty value (nondep := nondep) fun x => do
            visit fuel (body.instantiate1 x) (xs.push (n,x)) (lets.push (n,value)) ordinary count
        | .mdata _ body => visit fuel body xs lets ordinary count
        | _ =>
          for n in requiredLets do
            unless (lets.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected exactly one constructed context {n}"
          unless lets.size == 9 do throwError "Expected precisely nine outer lets"
          let fieldConst ← mkConstWithFreshMVarLevels
            `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field
          let literalConst ← mkConstWithFreshMVarLevels
            `Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits
          let (fieldResult, fieldUsed, fieldCount) ← applyInputs 512 (← inferType fieldConst) xs lets #[] 0
          let (literalResult, literalUsed, literalCount) ← applyInputs 512 (← inferType literalConst) xs lets #[] 0
          unless count == fieldCount + 44 do
            throwError "Expected exact inherited field context plus44 original A component/regular domains"
          for x in ordinary do
            unless fieldUsed.contains x || literalUsed.contains x do
              throwError "Original domain not consumed by either exact parent: {x}"
          let literal ← resultLets 8 literalResult
          compareField 96 fieldResult e literal #[] 0
          logInfo m!"FEIT_EXACT_CONTEXT_PASS target={count} field={fieldCount} literal={literalCount} lets={lets.size}"
    visit 512 info.type #[] #[] #[] 0

-- Raw direct edges only: no constant unfolding or external value traversal.
run_cmd do
  let target := `Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair
  let targetInfo ← getConstInfo target
  let some value := targetInfo.value? (allowOpaque := true) | throwError "Missing target value"
  -- Exact raw application peeling from the passed locator; no reduction.
  let rec splitApp : Nat → Expr → Array Expr → Nat → Expr × Array Expr × Nat × Bool
    | 0, e, args, used => (e, args.reverse, used, true)
    | fuel+1, .app f a, args, used => splitApp fuel f (args.push a) (used+1)
    | _+1, e, args, used => (e, args.reverse, used+1, false)
  for provider in #[
      `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field,
      `Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits] do
    if provider == `Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits then
      -- The diagnostic observed this exact stored continuation at step73.
      -- Unexpected structure or either finite cutoff rejects the audit.
      let mut current := value
      let mut charged : Nat := 0
      let mut outer : Nat := 0
      let mut outerDone := false
      while outer < 512 && !outerDone do
        outer := outer+1
        charged := charged+1
        match current with
        | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => current := b
        | _ => outerDone := true
      unless outerDone && outer == 321 do
        throwError "Exact observed literal outer spine differs or is cut: {outer}"
      let mut steps : Nat := 0
      let mut found := false
      while steps < 73 && charged < 4096 && !found do
        steps := steps+1
        charged := charged+1
        match current with
        | .lam _ _ b _ | .mdata _ b => current := b
        | .app .. =>
          let (h, args, used, cut) := splitApp (min 512 (4096-charged)) current #[] 0
          charged := charged+used
          unless !cut && args.size == 5 &&
              (h.isConstOf ``Exists.casesOn || h.isConstOf ``And.casesOn) do
            throwError "Unexpected or cut literal eliminator spine at step{steps}"
          if steps == 73 then
            unless h.isConstOf ``Exists.casesOn do
              throwError "Expected the observed Exists.casesOn at step73"
            let (ph, pargs, pused, pcut) := splitApp (min 512 (4096-charged)) args[3]! #[] 0
            charged := charged+pused
            unless !pcut && ph.isConstOf provider && pargs.size == 158 do
              throwError "Exact observed literal scrutinee head/arity not established"
            found := true
          else
            match args[4]! with
            | .lam .. => current := args[4]!
            | _ => throwError "Unexpected literal continuation at step{steps}"
        | _ => throwError "Unexpected raw constructor in observed literal spine at step{steps}"
      unless found && steps == 73 && charged <= 4096 do
        throwError "Observed literal spine not established within fixed bounds"
      logInfo m!"FEIT_DIRECT_PROVIDER {target} -> {provider}; observedSpineStep={steps}; scrutinee=3; arity=158; rawNodes={charged}"
    else
      let mut pending := #[value]
      let mut found := false
      let mut seenNodes : Std.HashSet ExprStructEq := {}
      let mut visited : Nat := 0
      while !pending.isEmpty && !found && visited < 65536 do
        let e := pending.back!
        pending := pending.pop
        visited := visited+1
        let key : ExprStructEq := ⟨e⟩
        if seenNodes.contains key then continue
        seenNodes := seenNodes.insert key
        if e.isConstOf provider then found := true
        else
          match e with
          | .app f a =>
            if provider == `Feit.OddDOriginalY1SelectedACExactFieldR67.same_selected_case_A_exact_field then
              pending := pending.push a |>.push f
            else
              pending := pending.push f |>.push a
          | .lam _ t b _ | .forallE _ t b _ => pending := pending.push t |>.push b
          | .letE _ t v b _ => pending := pending.push t |>.push v |>.push b
          | .mdata _ b | .proj _ _ b => pending := pending.push b
          | _ => pure ()
      unless found do throwError "Exact direct provider not found: {provider}; rawNodes={visited}; pending={pending.size}; capped={visited == 65536 && !pending.isEmpty}"
      logInfo m!"FEIT_DIRECT_PROVIDER {target} -> {provider}; rawNodes={visited}"

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalY1CaseASameFieldPairR68
  let some moduleIndex := env.getModuleIdx? moduleName | throwError "Missing module inventory"
  let some data := env.header.moduleData[moduleIndex.toNat]? | throwError "Missing module data"
  let mut count : Nat := 0
  for declaration in data.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Inventory type contains placeholder/free variable: {declaration}"
    match info.value? (allowOpaque := true) with
    | some value =>
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Inventory value contains placeholder/free variable: {declaration}"
    | none =>
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Unexpected inventory declaration without value: {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected inventory axiom {a}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    count := count+1
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
  logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName} count={count}"
