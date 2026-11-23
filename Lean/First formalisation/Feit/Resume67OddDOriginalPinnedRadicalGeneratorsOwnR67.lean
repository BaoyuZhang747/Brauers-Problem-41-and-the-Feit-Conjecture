import Feit.AxiomGate
import Feit.OddDOriginalPinnedRadicalGeneratorsR67

/-! Strict original corrected-radical audit. SAME finite-Gram input prefix,
four witnesses and all21 inherited clauses are compared against the passed
producer. New correction order, algebraic lifts, actual N/Uin automorphisms and
GIVEN theta equalities are rebuilt in the exact local context. Additional
primitive-domain checks deliberately distinguish exact kernel/root/X identities
from named containment in onto/U-image/trace inputs; full source and actual TYPE
review remains mandatory. All stored TYPE/VALUE flags and inventory are kept. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

feit_assert_module_axioms Feit.OddDOriginalPinnedRadicalGeneratorsR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalPinnedRadicalGeneratorsR67.original_radical_generators
feit_report_type Feit.OddDOriginalPinnedRadicalGeneratorsR67.original_radical_generators
#print Feit.OddDOriginalPinnedRadicalGeneratorsR67.original_radical_generators

private def hasConstant (expression : Expr) (name : Name) : Bool :=
  (expression.find? (fun e => e.isConstOf name)).isSome

run_cmd do
  let moduleName := `Feit.OddDOriginalPinnedRadicalGeneratorsR67
  let pn := Lean.mkPrivateNameCore moduleName
  let privateNames := #[`natural_kernel_transport,`odd_kernel_unique,`conjugation_commutes_of_central_defect,`finite_isometry_lift,`finite_lift_central_defect,`radical_intertwining,`radical_theta_invariant,`prime_action_units,`graph_action_units,`prime_embedding,`transfer_actual_pair,`actual_pair_from_matrix,`correctedAction,`correctedAction_val,`correctedAction._proof_1]
  let selected := #[moduleName ++ `original_radical_generators] ++
    privateNames.map (fun n => pn (moduleName ++ n))
  for declaration in selected do
    let info ← getConstInfo declaration
    if declaration == pn (moduleName ++ `correctedAction._proof_1) then
      match info with
      | .thmInfo _ => logInfo "FEIT_RADICAL_GENERATED_KIND correctedAction._proof_1 theorem"
      | _ => throwError "Changed exact correctedAction proof helper kind"
    let some value := info.value? (allowOpaque := true) | throwError "Missing original radical value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed original radical value {declaration}"
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
    if declaration != moduleName ++ `original_radical_generators then
      logInfo m!"FEIT_RADICAL_PRIVATE_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_RADICAL_PRIVATE_VALUE {declaration}: {value}"
  let localName (n : Name) := if n == `original_radical_generators then moduleName ++ n else pn (moduleName ++ n)
  let edges : Array (Name × Name) := #[(`original_radical_generators,pn (moduleName ++ `finite_isometry_lift)),
    (`original_radical_generators,pn (moduleName ++ `natural_kernel_transport)),
    (`original_radical_generators,pn (moduleName ++ `finite_lift_central_defect)),
    (`original_radical_generators,pn (moduleName ++ `correctedAction)),
    (`original_radical_generators,pn (moduleName ++ `correctedAction_val)),
    (`original_radical_generators,pn (moduleName ++ `prime_embedding)),
    (`original_radical_generators,pn (moduleName ++ `prime_action_units)),
    (`original_radical_generators,pn (moduleName ++ `graph_action_units)),
    (`original_radical_generators,pn (moduleName ++ `actual_pair_from_matrix)),
    (`actual_pair_from_matrix,pn (moduleName ++ `radical_intertwining)),
    (`actual_pair_from_matrix,pn (moduleName ++ `radical_theta_invariant)),
    (`actual_pair_from_matrix,pn (moduleName ++ `transfer_actual_pair)),
    (`radical_intertwining,pn (moduleName ++ `odd_kernel_unique)),
    (`correctedAction,pn (moduleName ++ `correctedAction._proof_1)),
    (`correctedAction._proof_1,pn (moduleName ++ `conjugation_commutes_of_central_defect)),
    (`original_radical_generators,`Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections),
    (`original_radical_generators,`Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction_theta),
    (`original_radical_generators,`Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphAction_theta),
    (`radical_intertwining,`Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup),
    (`radical_intertwining,`Feit.OddDOriginalSpinRadicalThetaR58.radicalMap_bijective),
    (`actual_pair_from_matrix,`Feit.OddDOriginalSpinRadicalThetaR58.theta_apply),
    (`correctedAction,`Feit.OddDOriginalPinnedCoordinateMapsR67.fixedRestriction),
    (`finite_isometry_lift,Lean.mkPrivateNameCore `Feit.OddDOriginalPinnedFiniteCorrectionsR67 `Feit.OddDOriginalPinnedFiniteCorrectionsR67.ratio_gram),
    (`transfer_actual_pair,Lean.mkPrivateNameCore `Feit.OddDOriginalFixedVolumeLowerR59 `Feit.OddDOriginalFixedVolumeLowerR59.base_surjective)]
  for (sourceKey,targetName) in edges do
    let source := localName sourceKey
    let info ← getConstInfo source
    let some value := info.value? (allowOpaque := true) | throwError "Missing provider body {source}"
    unless hasConstant value targetName do throwError "Missing exact direct radical provider {source} -> {targetName}"
    logInfo m!"FEIT_RADICAL_DIRECT_PROVIDER {source} -> {targetName}"
  for declaration in #[Lean.mkPrivateNameCore `Feit.OddDOriginalPinnedFiniteCorrectionsR67
      `Feit.OddDOriginalPinnedFiniteCorrectionsR67.ratio_gram,
      Lean.mkPrivateNameCore `Feit.OddDOriginalFixedVolumeLowerR59
      `Feit.OddDOriginalFixedVolumeLowerR59.base_surjective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing exact cached private value"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed exact cached private provider"
    logInfo m!"FEIT_RADICAL_CACHED_TYPE {declaration}: {info.type}"
    logInfo m!"FEIT_RADICAL_CACHED_VALUE {declaration}: {value}"
    logInfo m!"FEIT_RADICAL_CACHED_FLAGS_PASS {declaration} all8=false"

run_cmd do
  liftTermElabM do
    let moduleName := `Feit.OddDOriginalPinnedRadicalGeneratorsR67
    let childName := moduleName ++ `original_radical_generators
    let parentName := `Feit.OddDOriginalPinnedFiniteCorrectionsR67.original_finite_corrections
    let child ← getConstInfo childName
    let parent ← mkConstWithFreshMVarLevels parentName
    let parentType ← inferType parent
    let inheritedNames : Array Name := #[`S,`F,`K,`H,`H0,`T,`G,`hAlgClosed,`p,`hpPrime,
      `hp,`algebraPF,`algebraPK,`towerPFK,`f,`n,`hf,`hcard,`hn,`lengths,`a,`ha,
      `hodd,`hdim,`sigmaP,`hSigmaP,`phi0,`gamma0,`hcomm,`hgamma2,`e,`pi0,`piK,
      `ePin,`C,`Q,`B0,`hPhi0,`hGamma0,`hCover,`hGram,`hB0,`hQGram,`hQdet,`hQ2,
      `hQPrime,`hBasis,`j,`FH,`FT,`FZ,`hFZ,`hjF,`hPinnedF,`N,`model,`hN,`hj]
    let extraNames : Array Name := #[`hKernel,`hOnto,`Pbar,`Ubar,`piF,`r,`x,`y,`c,
      `hroot,`Uin,`hU,`thetaN,`psi,`htwo,`Xmatrix,`hX,`hformula]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some (_,x) := xs.find? (fun pair => pair.1 == n) | throwError "Missing original parameter {n}"
      pure x
    let namedApp (decl : Name) (xs : Array (Name × Expr)) : MetaM Expr := do
      let c ← mkConstWithFreshMVarLevels decl
      let slots ← forallTelescope (← inferType c) fun ys _ =>
        ys.mapM fun y => do
          let d ← getFVarLocalDecl y
          pure ((xs.find? (fun pair => pair.1 == d.userName)).map Prod.snd)
      mkAppOptM decl slots
    let equal (actual expected : Expr) (label : String) : MetaM Unit := do
      unless ← isDefEq actual expected do throwError "Changed original radical binding: {label}"
      logInfo m!"FEIT_RADICAL_EXACT {label}: {actual}"
    let conjunctions (expr : Expr) (count : Nat) : MetaM (Array Expr) := do
      let mut tail := expr
      let mut clauses := #[]
      for i in [:count] do
        if i+1 < count then
          unless tail.isAppOfArity ``And 2 do throwError "Missing radical conjunction {i}"
          clauses := clauses.push tail.getAppArgs[0]!
          tail := tail.getAppArgs[1]!
        else clauses := clauses.push tail
      pure clauses
    let mapApply (f x : Expr) : MetaM Expr := do
      pure (mkApp (← mkAppM ``DFunLike.coe #[f]) x)
    let subtypeVal (x : Expr) : MetaM Expr := mkAppM ``Subtype.val #[x]
    let unitVal (x : Expr) : MetaM Expr := mkAppM ``Units.val #[x]
    let mul (x y : Expr) : MetaM Expr := mkAppM ``HMul.hMul #[x,y]
    let inv (x : Expr) : MetaM Expr := mkAppM ``Inv.inv #[x]
    let det (x : Expr) : MetaM Expr := do mkAppM ``Matrix.det #[← unitVal x]
    let one (carrier : Expr) : MetaM Expr := mkAppOptM ``OfNat.ofNat #[some carrier,some (mkNatLit 1),none]
    let centreMembership (xs : Array (Name × Expr)) (x : Expr) : MetaM Expr := do
      let centre ← mkAppOptM ``Subgroup.center #[some (← get xs `H),none]
      let setFn ← mkAppM ``SetLike.coe #[centre]
      pure (mkApp setFn x)
    let subgroupType (s : Expr) : MetaM Expr := do
      let incl ← mkAppM ``Subgroup.subtype #[s]
      let ty ← inferType incl
      unless ty.isAppOf ``MonoidHom do throwError "Subgroup inclusion type changed"
      pure ty.getAppArgs[0]!
    let forallEq (actual domain : Expr) (expected : Expr → MetaM Expr) (label : String) : MetaM Unit := do
      let .forallE n d b bi := actual | throwError "Missing actual universal clause {label}"
      equal d domain (label ++ " domain")
      withLocalDecl n bi d fun x => do equal (b.instantiate1 x) (← expected x) label
    let extraDomains (xs : Array (Name × Expr)) : MetaM Unit := do
      for n in extraNames do
        let x ← get xs n
        logInfo m!"FEIT_RADICAL_EXTRA_DOMAIN {n}: {← inferType x}"
      let hKernelType ← inferType (← get xs `hKernel)
      let .forallE n d b bi := hKernelType | throwError "Natural kernel input not pointwise"
      equal d (← get xs `H0) "natural kernel SAME H0"
      withLocalDecl n bi d fun h => do
        let .forallE _ hypothesis result _ := b.instantiate1 h | throwError "Missing natural kernel antecedent"
        let image ← mapApply (← get xs `pi0) h
        equal hypothesis (← mkEq image (← one (← inferType image))) "natural kernel exact pi0=1"
        let clauses ← conjunctions result 2
        let centre ← mkAppOptM ``Subgroup.center #[some d,none]
        equal clauses[0]! (mkApp (← mkAppM ``SetLike.coe #[centre]) h) "kernel centrality ONLY"
        equal clauses[1]! (← mkEq (← mkAppM ``HPow.hPow #[h,mkNatLit 2]) (← one d)) "kernel square two ONLY"
      let hXType ← inferType (← get xs `hX)
      let shift ← namedApp ``Feit.CenteredJordanSumR2.shiftOperator
        ((xs.filter (fun pair => pair.1 != `K)).push (`K,← get xs `F))
      equal hXType (← mkEq (← get xs `Xmatrix) shift) "original X equals SAME shift"
      let rootType ← inferType (← get xs `hroot)
      let rootExpected ← namedApp ``Feit.OddDOriginalSpinRadicalThetaR58.OriginalRootInput
        (xs.push (`sigma,← get xs `FH))
      equal rootType rootExpected "SAME original root dictionary"
      for (n,required) in #[(`hOnto,#[`pi0,`B0]),(`hU,#[`Uin,`Ubar,`FH,`N,`model]),
          (`hformula,#[`thetaN,`psi,`Xmatrix,`piF,`Uin,`hU])] do
        let ty ← inferType (← get xs n)
        for key in required do
          let x ← get xs key
          unless (ty.find? (· == x)).isSome do throwError "Original {n} lost {key}"
      unless hasConstant (← inferType (← get xs `hOnto)) ``Matrix.det &&
          hasConstant (← inferType (← get xs `hformula))
            ``Feit.OddDOriginalFixedVolumeLowerR59.baseRadicalMap &&
          hasConstant (← inferType (← get xs `hformula)) ``Algebra.trace do
        throwError "Original onto or prescribed-trace dictionary changed"
      logInfo "FEIT_RADICAL_EXTRA_DOMAINS_PASS exactKernelRootX_and_namedContainment_NOT_complete_formula_identity"
    let rec newWitnesses (actual : Expr) (xs : Array (Name × Expr)) (en : Expr)
        (old : Array Expr) (block rp : Expr) (ws : Array Expr) : MetaM Unit := do
      if ws.size < 2 then
        unless actual.isAppOfArity ``Exists 2 do throwError "Missing actual geometric Spin lift"
        let .lam n d b bi := actual.getAppArgs[1]! | throwError "Lift predicate not lambda"
        equal d (← get xs `H) "SAME algebraic Spin lift carrier"
        withLocalDecl n bi d fun w => newWitnesses (b.instantiate1 w) xs en old block rp (ws.push w)
      else if ws.size == 2 then
        let cs ← conjunctions actual 5
        let embedding ← namedApp ``Feit.FiniteFieldFixedMatricesR3.unitEmbedding
          (((xs.filter (fun pair => pair.1 != `e)).push (`e,← mkAppOptM ``algebraMap #[some (← get xs `F),some (← get xs `K),none,none,none])).push
            (`I,← mkAppM ``Feit.CenteredJordanSumR2.Index #[← get xs `lengths]))
        let J ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection (xs.push (`s0,block))
        equal cs[0]! (← mkEq (← mapApply (← get xs `piK) ws[0]!) (← mapApply embedding rp)) "actual prime lift piK"
        equal cs[1]! (← mkEq (← mapApply (← get xs `piK) ws[1]!)
          (← mapApply embedding (← mul J (← inv old[1]!)))) "actual graph lift piK and J*EG inverse"
        for i in [:2] do
          let z ← mul (← mapApply (← get xs `FH) ws[i]!) (← inv ws[i]!)
          equal cs[i+2]! (← centreMembership xs z) s!"derived central Frobenius defect{i}"
        let rec automorphisms (e : Expr) (as_ : Array Expr) : MetaM Unit := do
          if as_.size < 4 then
            unless e.isAppOfArity ``Exists 2 do throwError "Missing corrected automorphism"
            let .lam n d b bi := e.getAppArgs[1]! | throwError "Corrected witness predicate not lambda"
            let carrier ← subgroupType (← get xs (if as_.size < 2 then `N else `Uin))
            let expected ← mkAppOptM ``MulAut #[some carrier,none]
            equal d expected s!"corrected automorphism SAME carrier{as_.size}"
            withLocalDecl n bi d fun w => automorphisms (b.instantiate1 w) (as_.push w)
          else
            let conclusions ← conjunctions e 6
            let nt ← subgroupType (← get xs `N)
            let ut ← subgroupType (← get xs `Uin)
            let ensymm ← mkAppM ``MulEquiv.symm #[en]
            for i in [:2] do
              forallEq conclusions[i]! nt (fun v => do
                let lhs ← subtypeVal (← mapApply ensymm (← mapApply as_[i]! v))
                let rhs ← mul (← mul ws[i]! (← subtypeVal (← mapApply ensymm (← mapApply old[i+2]! v)))) (← inv ws[i]!)
                mkEq lhs rhs) s!"corrected action AFTER SAME pinned generator{i}"
              forallEq conclusions[i+2]! ut (fun u => do
                mkEq (← subtypeVal (← mapApply as_[i+2]! u))
                  (← mapApply as_[i]! (← subtypeVal u))) s!"SAME original radical intertwining{i}"
              forallEq conclusions[i+4]! ut (fun u => do
                let thetaFn ← subtypeVal (← get xs `thetaN)
                mkEq (mkApp thetaFn (← mapApply as_[i+2]! u)) (mkApp thetaFn u))
                  s!"GIVEN theta invariant{i}"
            logInfo "FEIT_RADICAL_NEW_RESULTS_PASS lifts=2 automorphisms=4 final=6 SAME_N_Uin_theta"
        automorphisms cs[4]! #[]
      else throwError "Unexpected geometric-lift depth"
    let rec result (actual expected : Expr) (xs : Array (Name × Expr)) (en : Expr)
        (ws : Array Expr) : MetaM Unit := do
      if ws.size < 4 then
        unless actual.isAppOfArity ``Exists 2 && expected.isAppOfArity ``Exists 2 do
          throwError "Missing SAME original pinned witness"
        let .lam n d b bi := actual.getAppArgs[1]! | throwError "Child witness not lambda"
        let .lam pn pd pb pbi := expected.getAppArgs[1]! | throwError "Parent witness not lambda"
        unless n == pn && bi == pbi do throwError "Parent witness order changed"
        equal d pd s!"parent witness{ws.size}"
        withLocalDecl n bi d fun w => result (b.instantiate1 w) (pb.instantiate1 w) xs en (ws.push w)
      else
        let cs ← conjunctions actual 2
        equal cs[0]! expected "ALL21 inherited finite correction clauses"
        let .forallE n d b bi := cs[1]! | throwError "Missing all original graph blocks"
        equal d (← get xs `S) "actual block domain"
        withLocalDecl n bi d fun block => do
          let e := b.instantiate1 block
          unless e.isAppOfArity ``Exists 2 do throwError "Missing derived prime ratio"
          let .lam rn rd rb rbi := e.getAppArgs[1]! | throwError "Ratio predicate not lambda"
          equal rd (← inferType ws[0]!) "ratio SAME finite matrix domain"
          withLocalDecl rn rbi rd fun rp => do
            let rc ← conjunctions (rb.instantiate1 rp) 2
            let D ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection xs
            let J ← namedApp ``Feit.OddDOriginalCanonicalMatrixGeneratorsR67.graphCorrection (xs.push (`s0,block))
            let kp ← mul D (← inv ws[0]!)
            let determinant ← det kp
            let oneF ← one (← get xs `F)
            let negOne ← mkAppM ``Neg.neg #[oneF]
            let pos := mkApp2 (mkConst ``And) (← mkEq rp kp) (← mkEq determinant oneF)
            let neg := mkApp2 (mkConst ``And) (← mkEq rp (← mul J kp)) (← mkEq determinant negOne)
            equal rc[0]! (mkApp2 (mkConst ``Or) pos neg) "EXACT sign choice KP or LEFT J*KP"
            newWitnesses rc[1]! xs en ws block rp #[]
    let rec visit (a parent : Expr) (nf : Nat) (xs : Array (Name × Expr)) : MetaM Unit := do
      if nf < 69 then
        let .forallE n d b bi := a | throwError "Missing inherited domain {nf}"
        let .forallE pn pd pb pbi := parent | throwError "Parent domain count changed"
        unless bi == pbi && (n == pn || (bi == .instImplicit && !inheritedNames.contains pn)) do
          throwError "Inherited parameter name/binding changed at {nf}"
        equal d pd s!"inherited domain{nf}:{n}"
        withLocalDecl n bi d fun x => visit (b.instantiate1 x) (pb.instantiate1 x) (nf+1) (xs.push (n,x))
      else if nf < 87 then
        let .forallE n d b bi := a | throwError "Missing primitive original domain {nf}"
        unless n == extraNames[nf-69]! && bi == .default do throwError "Extra primitive domain order changed {nf}"
        withLocalDecl n bi d fun x => visit (b.instantiate1 x) parent (nf+1) (xs.push (n,x))
      else
        let .letE n d v b _ := a | throwError "Missing original eN let"
        let .letE pn pd pv pb _ := parent | throwError "Cached eN boundary changed"
        unless n == `eN && pn == `eN do throwError "Original eN name changed"
        equal d pd "SAME eN type"
        equal v pv "SAME eN value"
        for name in inheritedNames do
          let _ ← get xs name
          pure ()
        extraDomains xs
        logInfo "FEIT_RADICAL_INPUTS_PASS inherited=69 extra=18 required=76 lets=1"
        withLetDecl n d v fun en => result (b.instantiate1 en) (pb.instantiate1 en) xs en #[]
    visit child.type parentType 0 #[]
    let some value := child.value? (allowOpaque := true) | throwError "Missing public stored proof"
    lambdaLetTelescope value fun xs body => do
      let mut parameters : Array Expr := #[]
      for x in xs do
        unless (← getFVarLocalDecl x).isLet do parameters := parameters.push x
      unless parameters.size == 87 do throwError "Stored original parameter count changed"
      let expected := mkAppN (← mkConstWithFreshMVarLevels parentName) parameters[:69].toArray
      let some actual := body.find? (fun e => e.isAppOfArity parentName 69)
        | throwError "Missing ONE original finite correction application"
      equal actual expected "SAME full69-argument cached producer"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalPinnedRadicalGeneratorsR67
  let some moduleIndex := environment.getModuleIdx? moduleName | throwError "Missing radical module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]? | throwError "Missing radical inventory"
  let mut count : Nat := 0
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true) | throwError "Missing stored radical value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do throwError "Unclosed radical inventory entry {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    count := count+1
  logInfo m!"FEIT_RADICAL_INVENTORY_PASS {count}"
