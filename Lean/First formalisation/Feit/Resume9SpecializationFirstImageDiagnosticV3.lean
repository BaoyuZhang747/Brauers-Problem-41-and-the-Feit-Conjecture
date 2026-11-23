import Feit.AxiomGate
import Feit.SpecialLinearSkewProductImageR8

/-! WORK-ONLY draft. Exact typed substitution certificate, then one native
full-proposition comparison. No gate replacement or strict acceptance. -/
open Lean Meta Elab Command
namespace FeitSpecializationFirstImageWorkR9V3

private def guardExpr (label : String) (e : Expr) : MetaM Unit := do
  if e.hasExprMVar || e.hasLevelMVar || e.hasLevelParam || e.hasSorry || e.hasLooseBVars then
    throwError "Unclosed or sorry expression in {label}"

private def emit (data : Json) : MetaM Unit := do
  let text := data.compress
  if text.utf8ByteSize > 4 * 1024 * 1024 then
    throwError "Specialization certificate record exceeds bounded output limit"
  IO.eprintln s!"FEIT_SPECIALIZATION_CERT {text}"

private def image (e : Expr) (old values : Array Expr) : MetaM Expr := do
  unless old.size == values.size do throwError "Unequal substitution arrays"
  let result := e.replaceFVars old values
  -- Independent traversal checks the abstract/instantiate implementation's image.
  let direct := e.replace fun node => Id.run do
    for i in [:old.size] do
      if node == old[i]! then return some values[i]!
    return none
  unless result == direct do throwError "Substitution implementations disagree"
  guardExpr "substitution image" result
  return result

private def checkedType (e : Expr) : MetaM Expr := do
  guardExpr "kernel input" e
  match Kernel.check (← getEnv) (← getLCtx) e with
  | .error ex => throwError "Specialization kernel typing failed: {ex.toMessageData (← getOptions)}"
  | .ok type =>
    guardExpr "kernel inferred type" type
    return type

private def checkAssignment (type value : Expr) : MetaM Unit := do
  -- Kernel infer_app checks value against this exact substituted binder type.
  let _ ← checkedType (mkApp (mkLambda `expected .default type (mkBVar 0)) value)

private def checkTypeFormation (type : Expr) : MetaM Unit := do
  let sort ← checkedType type
  match Kernel.whnf (← getEnv) (← getLCtx) sort with
  | .error ex => throwError "Specialization type formation failed: {ex.toMessageData (← getOptions)}"
  | .ok normal => unless normal.isSort do throwError "Local declaration type is not a type"

private def replacement (index : Nat) (name : Name) (type : Expr) : MetaM (Option Expr) := do
  let fin2 := mkApp (mkConst ``Fin) (mkNatLit 2)
  let value? ← match index with
    | 1 =>
      unless name == `I do throwError "Expected index binder I"
      pure (some fin2)
    | 4 =>
      unless type.getAppFn.isConstOf ``Fintype do throwError "Expected Fintype binder"
      pure (some (← synthInstance type))
    | 5 =>
      unless type.getAppFn.isConstOf ``DecidableEq do throwError "Expected DecidableEq binder"
      pure (some (← synthInstance type))
    | 9 =>
      unless name == `w do throwError "Expected weight binder w"
      let term ← withLocalDeclD `i fin2 fun i => do
        let n ← mkAppM ``Fin.val #[i]
        let z ← mkAppM ``Int.ofNat #[n]
        mkLambdaFVars #[i] z
      pure (some term)
    | 11 =>
      unless name == `b do throwError "Expected graph binder b"
      pure (some (mkConst ``Bool.true))
    | 12 =>
      unless name == `e do throwError "Expected permutation binder e"
      pure (some (← mkAppM ``Equiv.refl #[fin2]))
    | _ => pure none
  match value? with
  | none => return none
  | some value =>
    let value ← instantiateMVars value
    guardExpr "specialized assignment" value
    checkAssignment type value
    return some value

private partial def rebuild (declaration : Name) (rows : Array LocalDecl)
    (originalHypothesis originalConclusion : Expr) (index : Nat)
    (old values : Array Expr) : MetaM Unit := do
  if index == rows.size then
    let hypothesis ← image originalHypothesis old values
    let conclusion ← image originalConclusion old values
    let a ← checkedType hypothesis
    let b ← checkedType conclusion
    unless a == mkSort Level.zero && b == mkSort Level.zero do
      throwError "Expected complete proposition types after specialization"
    emit <| Json.mkObj [
      ("kind", toJson "exact_pair"), ("declaration", toJson declaration.toString),
      ("original_hypothesis", toJson (reprStr originalHypothesis)),
      ("original_conclusion", toJson (reprStr originalConclusion)),
      ("specialized_hypothesis", toJson (reprStr hypothesis)),
      ("specialized_conclusion", toJson (reprStr conclusion)),
      ("mapped_declarations", toJson rows.size)]
    IO.eprintln s!"FEIT_SPECIALIZATION_NATIVE_BEGIN {declaration} 17 hsigma0 FULL_PROPOSITIONS_TYPED TOTAL {rows.size}"
    match Kernel.isDefEq (← getEnv) (← getLCtx) hypothesis conclusion with
    | .error ex => throwError "Native specialized comparison failed: {ex.toMessageData (← getOptions)}"
    | .ok true => throwError "Native specialization returned TRUE; generic comparison unresolved"
    | .ok false => IO.eprintln s!"FEIT_SPECIALIZATION_NATIVE_FALSE {declaration} 17 hsigma0 DIAGNOSTIC_ONLY"
  else
    let row := rows[index]!
    let type ← image row.type old values
    checkTypeFormation type
    let next (value : Expr) (kind : String) (oldValue newValue : Option Expr) : MetaM Unit := do
      checkAssignment type value
      emit <| Json.mkObj [
        ("kind", toJson kind), ("index", toJson index),
        ("name", toJson row.userName.toString), ("original_fvar", toJson (reprStr (mkFVar row.fvarId))),
        ("original_type", toJson (reprStr row.type)),
        ("original_let_value", toJson (oldValue.map reprStr)),
        ("transformed_let_value", toJson (newValue.map reprStr)),
        ("binder_info", toJson (reprStr row.binderInfoEx)),
        ("local_kind", toJson (reprStr row.kind)),
        ("nondep", toJson (match row with | .ldecl _ _ _ _ _ nd _ => some nd | _ => (none : Option Bool))),
        ("substituted_type", toJson (reprStr type)), ("assigned_term", toJson (reprStr value))]
      rebuild declaration rows originalHypothesis originalConclusion (index+1)
        (old.push (mkFVar row.fvarId)) (values.push value)
    match row with
    | .ldecl _ _ name _ originalValue nondep kind =>
      let value ← image originalValue old values
      checkAssignment type value
      withLetDecl name type value (fun fresh => next fresh "retained_typed_let" (some originalValue) (some value))
        (nondep := nondep) (kind := kind)
    | .cdecl _ _ name _ bi kind =>
      match ← replacement index name type with
      | some value => next value "specialized_typed_assignment" none none
      | none => withLocalDecl name bi type (fun fresh => next fresh "retained_fresh_local" none none) (kind := kind)

elab "feit_specialize_first_image_work_r9_v3 " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  unless declaration == ``Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square do
    throwError "Unexpected specialization target"
  liftTermElabM do
    for _ in (← getLCtx) do throwError "Expected empty outer diagnostic context"
    let info ← getConstInfo declaration
    unless info.type.hash == 1956134143 do throwError "Original declaration expression changed"
    unless info.levelParams.isEmpty do throwError "Unexpected universe parameters; no implicit universe specialization"
    guardExpr "original declaration" info.type
    emit <| Json.mkObj [("kind", toJson "original_declaration"),
      ("declaration", toJson declaration.toString), ("universe_mapping", toJson ([] : List String)),
      ("original_type", toJson (reprStr info.type))]
    forallTelescope info.type fun hypotheses conclusion => do
      unless hypotheses.size == 19 do throwError "Original telescope changed"
      -- Record the exact raw nineteen-forall spine, binder metadata and
      -- instantiated domains. Reject any difference in telescope opening.
      let mut rawCursor := info.type
      for hypothesis in hypotheses do
        match rawCursor with
        | .forallE name domain body bi =>
          let actual ← inferType hypothesis
          let decl ← hypothesis.fvarId!.getDecl
          unless actual == domain && decl.userName == name && decl.binderInfoEx == bi do
            throwError "Raw telescope binder differs from opened local"
          rawCursor := body.instantiate1 hypothesis
        | _ => throwError "Raw telescope has an unexpected let or reduced wrapper"
      unless rawCursor == conclusion do
        throwError "Raw original conclusion was reduced by telescope opening"
      let reconstructed ← mkForallFVars hypotheses conclusion
      unless reconstructed == info.type do
        throwError "Reconstructed original telescope differs structurally"
      emit <| Json.mkObj [("kind", toJson "original_telescope_reconstruction"),
        ("exact_reconstructed_type", toJson (reprStr reconstructed))]
      let selected ← hypotheses[17]!.fvarId!.getDecl
      let last ← hypotheses[18]!.fvarId!.getDecl
      unless selected.userName == `hsigma0 && last.userName == `hcomm do
        throwError "Expected hsigma0 and retained final hcomm"
      let hypothesisType ← inferType hypotheses[17]!
      let mut rows : Array LocalDecl := #[]
      for row in (← getLCtx) do
        guardExpr "original local type" row.type
        if let some value := row.value? (allowNondep := true) then guardExpr "original let value" value
        rows := rows.push row
      unless rows.size == 19 do throwError "Unrecorded original context entries"
      for i in [:19] do
        unless mkFVar rows[i]!.fvarId == hypotheses[i]! do throwError "Context/telescope order differs"
      guardExpr "original selected hypothesis" hypothesisType
      guardExpr "original conclusion" conclusion
      -- Original fvars are absent; every retained declaration is rebuilt fresh.
      withLCtx {} #[] <| rebuild declaration rows hypothesisType conclusion 0 #[] #[]

end FeitSpecializationFirstImageWorkR9V3
set_option stderrAsMessages false
set_option maxHeartbeats 2000000
feit_specialize_first_image_work_r9_v3 Feit.SpecialLinearSkewProductImageR8.firstImageAutomorphism_square
