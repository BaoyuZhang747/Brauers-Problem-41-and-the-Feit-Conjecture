import Feit.AxiomGate
import Feit.OddDOriginalPinnedFiniteCorrectionsR67

/-! Strict SAME-parent finite-correction audit. The original telescope, eN,
four witnesses and all thirteen original result clauses are compared directly
to the cached producer. Additional matrix expressions are rebuilt in that
same context with ordinary checked instance synthesis. No raw-suffix argument
assumption, carrier surrogate or transitive provider search is used. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.OddDOriginalPinnedFiniteCorrectionsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections
feit_report_type Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections
#print Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections

private def hasConstant (expression : Expr) (name : Name) : Bool :=
  (expression.find? (fun e => e.isConstOf name)).isSome

run_cmd do
  let moduleName := `Feit.OddDOriginalPinnedFiniteCorrectionsR67
  let privateName := Lean.mkPrivateNameCore moduleName
  let selected := #[moduleName ++ `original_finite_corrections] ++
    (#[`reflect_matrix,`finite_gram,`finite_graph_det,`ratio_gram,`product_gram,
      `isometry_det_square,`negative_ratio_det].map fun n => privateName (moduleName ++ n))
  for declaration in selected do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing finite-correction proof {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed finite-correction proof {declaration}"
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
    if declaration != moduleName ++ `original_finite_corrections then
      logInfo m!"FEIT_CORRECTION_PRIVATE_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_CORRECTION_PRIVATE_VALUE {declaration}: {value}"
  let info ← getConstInfo (moduleName ++ `original_finite_corrections)
  let some value := info.value? (allowOpaque := true) | throwError "Missing original correction proof"
  let providers := #[`Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators,
    privateName (moduleName ++ `finite_gram),privateName (moduleName ++ `finite_graph_det),
    privateName (moduleName ++ `ratio_gram),privateName (moduleName ++ `product_gram),
    privateName (moduleName ++ `isometry_det_square),privateName (moduleName ++ `negative_ratio_det),
    `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection_gram,
    `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection_gram,
    `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection_det,
    `Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram,
    `Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible,`sq_eq_one_iff]
  for provider in providers do
    unless hasConstant value provider do throwError "Missing direct original correction provider {provider}"
    logInfo m!"FEIT_CORRECTION_DIRECT_PROVIDER {provider}"
  let finiteInfo ← getConstInfo (privateName (moduleName ++ `finite_gram))
  let some finiteValue := finiteInfo.value? (allowOpaque := true) | throwError "Missing finite Gram proof"
  unless hasConstant finiteValue (privateName (moduleName ++ `reflect_matrix)) do
    throwError "Finite Gram proof does not use actual embedding reflection"
  logInfo "FEIT_CORRECTION_FINITE_REFLECTION_PROVIDER_PASS"

run_cmd do
  liftTermElabM do
    let childName := `Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections
    let parentName := `Feit.OddDOriginalPinnedCoordinateMapsR67.original_pinned_generators
    let child ← getConstInfo childName
    let parent ← mkConstWithFreshMVarLevels parentName
    let parentType ← inferType parent
    let required : Array Name := #[`S,`F,`K,`H,`H0,`T,`G,`hAlgClosed,`p,`hpPrime,
      `hp,`algebraPF,`algebraPK,`towerPFK,`f,`n,`hf,`hcard,`hn,`lengths,`a,`ha,
      `hodd,`hdim,`sigmaP,`hSigmaP,`phi0,`gamma0,`hcomm,`hgamma2,`e,`pi0,`piK,
      `ePin,`C,`Q,`B0,`hPhi0,`hGamma0,`hCover,`hGram,`hB0,`hQGram,`hQdet,`hQ2,
      `hQPrime,`hBasis,`j,`FH,`FT,`FZ,`hFZ,`hjF,`hPinnedF,`N,`model,`hN,`hj]
    let find (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some (_,x) := xs.find? (fun pair => pair.1 == n) | throwError "Missing original parameter {n}"
      pure x
    let namedApp (decl : Name) (xs : Array (Name × Expr)) : MetaM Expr := do
      let c ← mkConstWithFreshMVarLevels decl
      let slots ← forallTelescope (← inferType c) fun ys _ =>
        ys.mapM fun y => do
          let declInfo ← getFVarLocalDecl y
          pure ((xs.find? (fun pair => pair.1 == declInfo.userName)).map Prod.snd)
      mkAppOptM decl slots
    let conjunctions (expr : Expr) (count : Nat) : MetaM (Array Expr) := do
      let mut tail := expr
      let mut clauses := #[]
      for i in [:count] do
        if i+1 < count then
          unless tail.isAppOfArity ``And 2 do throwError "Missing correction conjunction at {i}"
          clauses := clauses.push tail.getAppArgs[0]!
          tail := tail.getAppArgs[1]!
        else clauses := clauses.push tail
      pure clauses
    let equal (actual expected : Expr) (label : String) : MetaM Unit := do
      unless ← isDefEq actual expected do throwError "Exact finite correction changed: {label}"
      logInfo m!"FEIT_CORRECTION_EXACT {label}: {actual}"
    let val (u : Expr) : MetaM Expr := mkAppM ``Units.val #[u]
    let mul (x y : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[x,y]
    let inv (u : Expr) : MetaM Expr := mkAppM ``Inv.inv #[u]
    let det (u : Expr) : MetaM Expr := do mkAppM ``Matrix.det #[← val u]
    let gramExpr (B u : Expr) : MetaM Expr := do
      let v ← val u
      let tr ← mkAppM ``Matrix.transpose #[v]
      mul (← mul tr B) v
    let membership (xs : Array (Name × Expr)) (u : Expr) : MetaM Expr := do
      let iff ← inferType (← namedApp ``Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram
        (xs.push (`u,u)))
      unless iff.isAppOfArity ``Iff 2 do throwError "Original orthogonal characterization changed"
      pure iff.getAppArgs[0]!
    let rec results (actual expected : Expr) (xs : Array (Name × Expr))
        (ws : Array Expr) : MetaM Unit := do
      if ws.size < 4 then
        unless actual.isAppOfArity ``Exists 2 && expected.isAppOfArity ``Exists 2 do
          throwError "Missing SAME original constructed witness"
        let .lam n d b bi := actual.getAppArgs[1]! | throwError "New witness not lambda"
        let .lam pn pd pb pbi := expected.getAppArgs[1]! | throwError "Parent witness not lambda"
        unless n == pn && bi == pbi do throwError "Original witness order/binding changed"
        equal d pd s!"witness{ws.size} SAME original domain"
        withLocalDecl n bi d fun w => results (b.instantiate1 w) (pb.instantiate1 w) xs (ws.push w)
      else
        let clauses ← conjunctions actual 21
        let inherited ← conjunctions expected 13
        for i in [:13] do equal clauses[i]! inherited[i]! s!"inherited{i}"
        let B ← namedApp ``Feit.OddDOriginalOrthogonalOddChainsR58.gram xs
        let D ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection xs
        let sigmaF ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCoefficient xs
        let sigmaFn ← mkAppM ``DFunLike.coe #[sigmaF]
        let sigmaB ← mkAppM ``Matrix.map #[B,sigmaFn]
        let KP ← mul D (← inv ws[0]!)
        let field ← find xs `F
        let one ← mkAppOptM ``OfNat.ofNat #[some field,some (mkNatLit 1),none]
        let minusOne ← mkAppM ``Neg.neg #[one]
        let detKP ← det KP
        equal clauses[13]! (← mkEq (← gramExpr B ws[0]!) sigmaB) "finite prime Gram"
        equal clauses[14]! (← mkEq (← gramExpr B ws[1]!) B) "finite graph Gram"
        equal clauses[15]! (← mkEq (← det ws[1]!) minusOne) "finite graph determinant"
        equal clauses[16]! (← mkEq (← gramExpr B KP) B) "ordered D*EP^-1 Gram"
        equal clauses[17]! (← membership xs KP) "ordered D*EP^-1 original orthogonal"
        equal clauses[18]! (← mkEq (← mkAppM ``HPow.hPow #[detKP,mkNatLit 2]) one) "prime ratio determinant square"
        let pos ← mkEq detKP one
        let neg ← mkEq detKP minusOne
        equal clauses[19]! (mkApp2 (mkConst ``Or) pos neg) "prime ratio exact sign alternative"
        let .forallE s0 sd sb sbi := clauses[20]! | throwError "Missing all-original-block conclusion"
        equal sd (← find xs `S) "original graph block carrier"
        withLocalDecl s0 sbi sd fun block => do
          let gc ← conjunctions (sb.instantiate1 block) 4
          let J ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection (xs.push (`s0,block))
          let KG ← mul J (← inv ws[1]!)
          equal gc[0]! (← mkEq (← gramExpr B KG) B) "ordered J*EG^-1 Gram"
          equal gc[1]! (← membership xs KG) "ordered J*EG^-1 original orthogonal"
          equal gc[2]! (← mkEq (← det KG) one) "ordered J*EG^-1 determinant1"
          let .forallE hn hd hb hbi := gc[3]! | throwError "Missing negative sign implication"
          equal hd neg "derived negative prime sign antecedent"
          withLocalDecl hn hbi hd fun hyp => do
            let jc ← conjunctions (hb.instantiate1 hyp) 3
            let JK ← mul J KP
            equal jc[0]! (← mkEq (← gramExpr B JK) B) "LEFT J*Kp Gram"
            equal jc[1]! (← membership xs JK) "LEFT J*Kp original orthogonal"
            equal jc[2]! (← mkEq (← det JK) one) "LEFT J*Kp determinant1"
        logInfo "FEIT_CORRECTION_RESULTS_PASS inherited=13 outer=21 graph=4 negative=3 witnesses=4"
    let rec visit (actual expected : Expr) (nf : Nat) (xs : Array (Name × Expr)) : MetaM Unit := do
      if nf > 69 then throwError "Original finite-correction telescope exceeded"
      match actual,expected with
      | .forallE n d b bi, .forallE pn pd pb pbi =>
        unless bi == pbi && (n == pn || (bi == .instImplicit && !required.contains pn)) do
          throwError "Original named domain order/binding changed at {nf}"
        equal d pd s!"domain{nf}:{n}"
        withLocalDecl n bi d fun x => visit (b.instantiate1 x) (pb.instantiate1 x) (nf+1) (xs.push (n,x))
      | .letE n d v b _, .letE pn pd pv pb _ =>
        unless nf == 69 && n == `eN && pn == `eN do throwError "Original eN boundary changed"
        equal d pd "SAME original eN type"
        equal v pv "SAME whole original eN value"
        for n in required do
          let _ ← find xs n
          pure ()
        unless required.size == 58 do throwError "Original required-name census changed"
        logInfo "FEIT_CORRECTION_INPUTS_PASS foralls=69 required=58 lets=1"
        withLetDecl n d v fun en => results (b.instantiate1 en) (pb.instantiate1 en) xs #[]
      | _,_ => throwError "Original finite-correction telescope no longer matches cached producer"
    withOptions (fun o => o.setBool `pp.explicit false) do visit child.type parentType 0 #[]
    let some proof := child.value? (allowOpaque := true) | throwError "Missing public proof"
    lambdaLetTelescope proof fun xs body => do
      let mut parameters : Array Expr := #[]
      for x in xs do
        unless (← getFVarLocalDecl x).isLet do parameters := parameters.push x
      unless parameters.size == 69 do throwError "Original stored parameter count changed"
      let expectedCall := mkAppN (← mkConstWithFreshMVarLevels parentName) parameters
      let some actualCall := body.find? (fun e => e.isAppOfArity parentName 69)
        | throwError "Missing full original pinned producer application"
      equal actualCall expectedCall "SAME full original producer application"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalPinnedFiniteCorrectionsR67
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing correction module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing correction inventory"
  let mut count : Nat := 0
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored correction value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed correction inventory entry {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_CORRECTION_INVENTORY_PASS {count}"
