import Feit.AxiomGate
import Feit.OddDOriginalPinnedRegularGeneratorsR67

/-! Exact SAME regular-representative audit. The complete original radical
producer domain and result are compared in one local context. Only the actual
torus Lang input is added; all old witnesses are aligned before checking literal
quotient representatives and full GIVEN-N conjugation in the required order.
Full stored TYPE/VALUE flags, private provider display and inventory remain. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.OddDOriginalPinnedRegularGeneratorsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators
feit_report_type Feit.OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators
#print Feit.OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators

private def hasConstant (expression : Expr) (name : Name) : Bool :=
  (expression.find? (fun e => e.isConstOf name)).isSome

run_cmd do
  let moduleName := `Feit.OddDOriginalPinnedRegularGeneratorsR67
  let helper := Lean.mkPrivateNameCore moduleName (moduleName ++ `regular_conjugation_from_spin_formula)
  let main := moduleName ++ `original_regular_generators
  let cached := Lean.mkPrivateNameCore `Feit.OddDOriginalY1CaseARegularLiftR67
    `Feit.OddDOriginalY1CaseARegularLiftR67.regular_lift_of_adjoint_fixed
  for declaration in #[main,helper,cached] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored regular value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed stored regular value {declaration}"
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
    if declaration != main then
      logInfo m!"FEIT_REGULAR_PRIVATE_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_REGULAR_PRIVATE_VALUE {declaration}: {value}"
  let edges : Array (Name × Name) := #[(main,helper),(main,cached),
    (main,`Feit.OddDOriginalPinnedRadicalGeneratorsR67.original_radical_generators),
    (main,``QuotientGroup.eq_iff_div_mem),
    (helper,`Feit.OddDOriginalEquivariantSpinEmbeddingR59.spinIntoN_model)]
  for (source,target) in edges do
    let info ← getConstInfo source
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored provider source"
    unless hasConstant value target do throwError "Missing exact regular provider {source} -> {target}"
    logInfo m!"FEIT_REGULAR_DIRECT_PROVIDER {source} -> {target}"

run_cmd do
  liftTermElabM do
    let childName := `Feit.OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators
    let parentName := `Feit.OddDOriginalPinnedRadicalGeneratorsR67.original_radical_generators
    let child ← getConstInfo childName
    let parent ← mkConstWithFreshMVarLevels parentName
    let parentType ← inferType parent
    let required : Array Name := #[`S,`F,`K,`H,`H0,`T,`G,`hAlgClosed,`p,`hpPrime,`hp,`algebraPF,`algebraPK,`towerPFK,`f,`n,`hf,`hcard,`hn,`lengths,`a,`ha,`hodd,`hdim,`sigmaP,`hSigmaP,`phi0,`gamma0,`hcomm,`hgamma2,`e,`pi0,`piK,`ePin,`C,`Q,`B0,`hPhi0,`hGamma0,`hCover,`hGram,`hB0,`hQGram,`hQdet,`hQ2,`hQPrime,`hBasis,`j,`FH,`FT,`FZ,`hFZ,`hjF,`hPinnedF,`N,`model,`hN,`hj,`hKernel,`hOnto,`Pbar,`Ubar,`piF,`r,`x,`y,`c,`hroot,`Uin,`hU,`thetaN,`psi,`htwo,`Xmatrix,`hX,`hformula,`hLangT]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some (_,x) := xs.find? (fun pair => pair.1 == n) | throwError "Missing original regular parameter {n}"
      pure x
    let equal (a e : Expr) (label : String) : MetaM Unit := do
      unless ← isDefEq a e do throwError "Changed original regular binding: {label}"
      logInfo m!"FEIT_REGULAR_EXACT {label}: {a}"
    let conjunctions (expr : Expr) (count : Nat) : MetaM (Array Expr) := do
      let mut tail := expr
      let mut clauses := #[]
      for i in [:count] do
        if i+1 < count then
          unless tail.isAppOfArity ``And 2 do throwError "Missing regular conjunction {i}"
          clauses := clauses.push tail.getAppArgs[0]!
          tail := tail.getAppArgs[1]!
        else clauses := clauses.push tail
      pure clauses
    let mapApply (f x : Expr) : MetaM Expr := do pure (mkApp (← mkAppM ``DFunLike.coe #[f]) x)
    let val (x : Expr) : MetaM Expr := mkAppM ``Subtype.val #[x]
    let mul (x y : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[x,y]
    let inv (x : Expr) : MetaM Expr := mkAppM ``Inv.inv #[x]
    let checkLang (ty : Expr) (xs : Array (Name × Expr)) : MetaM Unit := do
      let .forallE n d b bi := ty | throwError "Lang dictionary not pointwise"
      equal d (← get xs `T) "SAME original torus Lang target"
      withLocalDecl n bi d fun t => do
        let e := b.instantiate1 t
        unless e.isAppOfArity ``Exists 2 do throwError "Lang dictionary missing preimage"
        let .lam bn bd bb bbi := e.getAppArgs[1]! | throwError "Lang witness predicate not lambda"
        equal bd d "SAME original Lang preimage torus"
        withLocalDecl bn bbi bd fun q => do
          equal (bb.instantiate1 q)
            (← mkEq (← mul (← mapApply (← get xs `FT) q) (← inv q)) t)
            "exact positive FT(b)*b inverse=t"
    let rec newResult : Nat → Expr → Array (Name × Expr) → Array Expr → Array Expr → MetaM Unit
      | 0, _, _, _, _ => throwError "Regular new-result fuel exhausted"
      | fuel+1, actual, xs, old, ws => do
        if ws.size < 4 then
          unless actual.isAppOfArity ``Exists 2 do throwError "Missing actual regular representative"
          let .lam n d b bi := actual.getAppArgs[1]! | throwError "Regular witness predicate not lambda"
          equal d (← get xs (if ws.size < 2 then `G else `T)) s!"regular witness carrier{ws.size}"
          withLocalDecl n bi d fun x => newResult fuel (b.instantiate1 x) xs old (ws.push x)
        else
          let cs ← conjunctions actual 4
          let diagonal ← mkAppM ``Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel #[← get xs `j]
          let quotient ← mkAppOptM ``QuotientGroup.mk' #[none,none,some diagonal,none]
          for i in [:2] do
            let pair ← mkAppM ``Prod.mk #[old[i+5]!,ws[i+2]!]
            equal cs[i]! (← mkEq (← val (← mapApply (← get xs `model) ws[i]!))
              (← mapApply quotient pair)) s!"literal SAME h{i} regular quotient representative"
            let .forallE n d b bi := cs[i+2]! | throwError "Missing full GIVEN N regular action"
            let nt ← inferType (← mkAppM ``Subgroup.subtype #[← get xs `N])
            unless nt.isAppOf ``MonoidHom do throwError "Original N subtype API changed"
            equal d nt.getAppArgs[0]! s!"full GIVEN N domain{i}"
            withLocalDecl n bi d fun v => do
              let lhs ← val (← mapApply old[i+7]! v)
              let rhs ← mul (← mul ws[i]! (← val (← mapApply old[i+2]! v))) (← inv ws[i]!)
              equal (b.instantiate1 v) (← mkEq lhs rhs) s!"regular conjugation AFTER SAME pinned generator{i}"
          logInfo "FEIT_REGULAR_NEW_RESULTS_PASS actual_G=2 actual_T=2 quotient=2 full_N=2"
    let rec alignedExists : Nat → Expr → Expr → Array (Name × Expr) → Array Expr → Nat →
        (Expr → Expr → Array Expr → MetaM Unit) → MetaM Unit
      | 0, _, _, _, _, _, _ => throwError "Regular inherited-witness fuel exhausted"
      | fuel+1, a, e, xs, old, target, next => do
        if old.size == target then next a e old
        else
          unless a.isAppOfArity ``Exists 2 && e.isAppOfArity ``Exists 2 do throwError "Missing inherited original witness"
          let .lam n d b bi := a.getAppArgs[1]! | throwError "Child original witness not lambda"
          let .lam pn pd pb pbi := e.getAppArgs[1]! | throwError "Parent original witness not lambda"
          unless n == pn && bi == pbi do throwError "Original witness order changed"
          equal d pd s!"SAME inherited witness{old.size}"
          withLocalDecl n bi d fun x => alignedExists fuel (b.instantiate1 x) (pb.instantiate1 x)
            xs (old.push x) target next
    let results (a e : Expr) (xs : Array (Name × Expr)) : MetaM Unit := do
      alignedExists 12 a e xs #[] 4 fun a e old => do
        let ac ← conjunctions a 2
        let ec ← conjunctions e 2
        equal ac[0]! ec[0]! "ALL21 original finite corrections"
        let .forallE n d b bi := ac[1]! | throwError "Missing original block quantifier"
        let .forallE pn pd pb pbi := ec[1]! | throwError "Parent block boundary changed"
        unless n == pn && bi == pbi do throwError "Original block binding changed"
        equal d pd "SAME original graph block"
        withLocalDecl n bi d fun block => do
          alignedExists 12 (b.instantiate1 block) (pb.instantiate1 block) xs old 5 fun a e old => do
            let ar ← conjunctions a 2
            let er ← conjunctions e 2
            equal ar[0]! er[0]! "SAME ordered RP sign choice"
            alignedExists 12 ar[1]! er[1]! xs old 7 fun a e old => do
              let al ← conjunctions a 5
              let el ← conjunctions e 5
              for i in [:4] do equal al[i]! el[i]! s!"SAME lift/central-defect clause{i}"
              alignedExists 12 al[4]! el[4]! xs old 11 fun a e old => do
                let ca ← conjunctions a 2
                equal ca[0]! e "ALL6 original corrected/radical/GIVEN-theta clauses"
                newResult 5 ca[1]! xs old #[]
    let rec visit : Nat → Expr → Expr → Nat → Array (Name × Expr) → MetaM Unit
      | 0, _, _, _, _ => throwError "Regular input telescope fuel exhausted"
      | fuel+1, a, e, nf, xs => do
        if nf < 87 then
          let .forallE n d b bi := a | throwError "Missing inherited original domain{nf}"
          let .forallE pn pd pb pbi := e | throwError "Cached original domain count changed"
          unless bi == pbi && (n == pn || (bi == .instImplicit && !required.contains pn)) do
            throwError "Inherited original binder name/order changed{nf}"
          equal d pd s!"inherited domain{nf}:{n}"
          withLocalDecl n bi d fun x => visit fuel (b.instantiate1 x) (pb.instantiate1 x) (nf+1) (xs.push (n,x))
        else if nf == 87 then
          let .forallE n d b bi := a | throwError "Missing actual torus Lang dictionary"
          unless n == `hLangT && bi == .default do throwError "Unexpected extra public input"
          checkLang d xs
          withLocalDecl n bi d fun x => visit fuel (b.instantiate1 x) e 88 (xs.push (n,x))
        else
          let .letE n d v b _ := a | throwError "Missing SAME original eN"
          let .letE pn pd pv pb _ := e | throwError "Cached eN boundary changed"
          unless n == `eN && pn == `eN do throwError "Original eN name changed"
          equal d pd "SAME original eN type"
          equal v pv "SAME original eN value"
          for n in required do
            let _ ← get xs n
            pure ()
          logInfo "FEIT_REGULAR_INPUTS_PASS inherited=87 newLang=1 required=77 lets=1"
          withLetDecl n d v fun en => results (b.instantiate1 en) (pb.instantiate1 en) xs
    visit 89 child.type parentType 0 #[]
    let some value := child.value? (allowOpaque := true) | throwError "Missing public regular value"
    lambdaLetTelescope value fun xs body => do
      let mut parameters : Array Expr := #[]
      for x in xs do
        unless (← getFVarLocalDecl x).isLet do parameters := parameters.push x
      unless parameters.size == 88 do throwError "Stored regular parameter count changed"
      let expected := mkAppN (← mkConstWithFreshMVarLevels parentName) parameters[:87].toArray
      let some actual := body.find? (fun e => e.isAppOfArity parentName 87)
        | throwError "Missing full original radical producer application"
      equal actual expected "SAME full87-argument original radical producer"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalPinnedRegularGeneratorsR67
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing regular module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing regular inventory"
  let mut count : Nat := 0
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored regular value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed regular inventory entry {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_REGULAR_INVENTORY_PASS {count}"
