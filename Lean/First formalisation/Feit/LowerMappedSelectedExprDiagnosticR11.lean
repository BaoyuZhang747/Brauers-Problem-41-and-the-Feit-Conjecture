import Feit.SourceChosenLeviLinearMappedValueR11
import Feit.SourceChosenLeviLinearSelectedTupleR11
import Lean

/-! WORK diagnostic only. Inspect stored declaration types using symbolic,
untyped free-variable placeholders and raw de Bruijn substitution. No reduction,
type inference, proof checking, or definitional-equality decision is performed.
Different syntax is not a mathematical mismatch or a diagnosis of the OOM.
Cached Expr hashes are non-cryptographic fingerprints, never equality evidence. -/
open Lean Elab Command
set_option maxHeartbeats 800000

namespace Feit.LowerMappedSelectedExprDiagnosticR11

private def clip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n) ++ (if s.length > n then "[truncated]" else "")

private def levelText : Nat → Level → String
  | 0, _ => "..."
  | _+1, .zero => "0"
  | n+1, .succ u => "S(" ++ levelText n u ++ ")"
  | n+1, .max u v => "max(" ++ levelText n u ++ "," ++ levelText n v ++ ")"
  | n+1, .imax u v => "imax(" ++ levelText n u ++ "," ++ levelText n v ++ ")"
  | _, .param p => "param:" ++ clip 120 p.toString
  | _, .mvar _ => "level-mvar"

private def spine : Nat → Expr → List Expr → Option (Expr × List Expr)
  | 0, _, _ => none
  | n+1, .app f a, as => spine n f (a :: as)
  | _+1, e, as => some (e, as)

private def atomText : Expr → String
  | .const n us => "const:" ++ clip 320 n.toString ++ " levels=" ++
      clip 320 (String.intercalate "," ((us.take 8).map (levelText 5)))
  | .fvar f => "fvar:" ++ clip 160 f.name.toString
  | .bvar i => s!"bvar:{i}"
  | .mvar _ => "mvar"
  | .sort u => "sort:" ++ clip 320 (levelText 5 u)
  | .lam .. => "lam"
  | .forallE .. => "forall"
  | .letE .. => "let"
  | .lit .. => "literal"
  | .mdata .. => "metadata"
  | .proj n i _ => s!"proj:{clip 320 n.toString}:{i}"
  | .app .. => "application"

private def brief (e : Expr) : String :=
  match spine 64 e [] with
  | none => s!"spine-budget hash={e.hash}"
  | some (h, as) => s!"{atomText h} argc={as.length} hash={e.hash}"

private inductive Item where
  | expr (path : String) (depth : Nat) (a b : Expr)
  | level (path : String) (depth : Nat) (a b : Level)

private structure Comparison where
  status : String
  detail : String
  remaining : Nat

private def stop (status detail : String) (remaining : Nat) : Comparison :=
  ⟨status, clip 1200 detail, remaining⟩

-- The work list bounds visits even for expressions with extensive DAG sharing.
-- No pointer-identity shortcut: safe traversal may report UNKNOWN at its budget.
-- The second mode erases binder names/annotations only. It is NOT advertised as
-- Lean's full alpha-equivalence relation; opaque metadata remains UNKNOWN.
private def compareWork : Bool → Nat → List Item → Comparison
  | _, fuel, [] => stop "equal" "complete bounded structural traversal" fuel
  | _, 0, _ => stop "unknown" "node budget exhausted" 0
  | erase, fuel+1, .expr p depth a b :: rest =>
    if depth > 128 then stop "unknown" (p ++ ": depth budget") fuel else
    let child := fun suffix x y => Item.expr (p ++ suffix) (depth+1) x y
    let bad := fun () => stop "different" (p ++ ": " ++ brief a ++ " <> " ++ brief b) fuel
    match a, b with
    | .app f x, .app g y => compareWork erase fuel (child ".fn" f g :: child ".arg" x y :: rest)
    | .bvar i, .bvar j => if i == j then compareWork erase fuel rest else bad ()
    | .fvar i, .fvar j => if i == j then compareWork erase fuel rest else bad ()
    | .mvar _, _ | _, .mvar _ => stop "unknown" (p ++ ": unexpected metavariable") fuel
    | .sort u, .sort v => compareWork erase fuel (.level (p ++ ".level") (depth+1) u v :: rest)
    | .const n us, .const m vs =>
      if n != m || us.length != vs.length then bad () else
      if us.length > 8 then stop "unknown" (p ++ ": universe arity budget") fuel else
      let levels := ((us.zip vs).zipIdx).map fun ((u,v),i) =>
        Item.level (p ++ s!".universe[{i}]") (depth+1) u v
      compareWork erase fuel (levels ++ rest)
    | .lam n t v bi, .lam m s w bj
    | .forallE n t v bi, .forallE m s w bj =>
      if !erase && (n != m || bi != bj) then
        stop "different" (p ++ s!": binder name/annotation {n}/{reprStr bi} <> {m}/{reprStr bj}") fuel
      else compareWork erase fuel (child ".type" t s :: child ".body" v w :: rest)
    | .letE n t v b nd, .letE m s w c ne =>
      if nd != ne || (!erase && n != m) then stop "different" (p ++ ": let metadata") fuel
      else compareWork erase fuel (child ".type" t s :: child ".value" v w :: child ".body" b c :: rest)
    | .lit x, .lit y => if x == y then compareWork erase fuel rest else bad ()
    | .proj n i x, .proj m j y =>
      if n == m && i == j then compareWork erase fuel (child ".projected" x y :: rest) else bad ()
    | .mdata _ _, .mdata _ _ => stop "unknown" (p ++ ": unshared metadata; not discarded") fuel
    | _, _ => bad ()
  | erase, fuel+1, .level p depth u v :: rest =>
    if depth > 128 then stop "unknown" (p ++ ": level depth budget") fuel else
    let child := fun suffix x y => Item.level (p ++ suffix) (depth+1) x y
    let bad := fun () => stop "different" (p ++ ": " ++ levelText 5 u ++ " <> " ++ levelText 5 v) fuel
    match u, v with
    | .zero, .zero => compareWork erase fuel rest
    | .succ a, .succ b => compareWork erase fuel (child ".succ" a b :: rest)
    | .max a b, .max c d | .imax a b, .imax c d =>
      compareWork erase fuel (child ".left" a c :: child ".right" b d :: rest)
    | .param n, .param m => if n == m then compareWork erase fuel rest else bad ()
    | .mvar _, _ | _, .mvar _ => stop "unknown" (p ++ ": universe metavariable") fuel
    | _, _ => bad ()

private def report (label : String) (a b : Expr) : CommandElabM Unit := do
  let raw := compareWork false 8192 [.expr "root" 0 a b]
  let erased := compareWork true 8192 [.expr "root" 0 a b]
  logInfo m!"COMPARE {label}: raw={raw.status} visited={8192-raw.remaining} {raw.detail}"
  logInfo m!"COMPARE {label}: binder_erased={erased.status} visited={8192-erased.remaining} {erased.detail}"

private structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  deriving Inhabited

private def peel : Nat → Expr → Array Binder → Except String (Array Binder × Expr)
  | 0, .forallE .., _ => .error "extra forall binder"
  | 0, .letE .., _ => .error "unexpected telescope let"
  | 0, e, bs => .ok (bs, e)
  | n+1, .forallE nm ty body bi, bs => peel n body (bs.push ⟨nm,ty,bi⟩)
  | _+1, _, _ => .error "missing forall binder or unexpected telescope node"

private def eqParts (e : Expr) : CommandElabM (Expr × Expr × Expr) := do
  match spine 8 e [] with
  | some (.const n _, [ty,a,b]) =>
    if n == ``Eq then return (ty,a,b) else throwError "Conclusion head is not raw Eq"
  | _ => throwError "Conclusion is not a raw three-argument Eq"

private def readType (name : Name) (count : Nat) : CommandElabM (Array Binder × Expr) := do
  let env ← getEnv
  let some info := env.find? name | throwError "Missing exact target {name}"
  if !info.levelParams.isEmpty then throwError "Unexpected declaration universe parameters: {name}"
  if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
    throwError "Original stored type is not closed: {name}"
  let .ok pair := peel count info.type #[] | throwError "Unexpected raw telescope: {name}"
  logInfo m!"DECL {name} levels=[] binders={count} stored_type_hash={info.type.hash}"
  return pair

run_cmd do
  let mappedName := ``Feit.SourceChosenLeviLinearMappedValueR11.raw_mapped_value
  let selectedName := ``Feit.SourceChosenLeviLinearSelectedTupleR11.raw_selected_tuple
  let (mb, mr) ← readType mappedName 41
  let (sb, sr) ← readType selectedName 39
  let symbols : Array Expr := (Array.range 41).map fun i =>
    mkFVar ⟨Name.num `lower124Symbolic i⟩
  let mapping : Array Nat := (Array.range 37) ++ #[38,40]
  let selectedArgs := mapping.map fun i => symbols[i]!
  logInfo "SCHEMA lower124-symbolic-v1; no typed application, no defeq/normalization; all comparisons are syntactic"
  logInfo "LIMITS comparisons8192nodes/depth128, spines64, universeArity8; hashes are not equality certificates"
  logInfo "MAPPING selected[0..36]=mapped[0..36], selected37=mapped38, selected38=mapped40; omit mapped37,39"
  let mut domains : Array Expr := #[]
  for i in [:41] do
    let b := mb[i]!
    if b.type.looseBVarRange > i then throwError "Mapped domain dependency escapes prefix {i}"
    let ty := b.type.instantiateRev (symbols.extract 0 i)
    if ty.hasMVar || ty.hasLooseBVars then throwError "Invalid mapped domain image {i}"
    domains := domains.push ty
    logInfo m!"MAPPED[{i}] name={clip 160 b.name.toString} info={reprStr b.info} {brief ty}"
  for i in [:39] do
    let b := sb[i]!
    let j := mapping[i]!
    if b.type.looseBVarRange > i then throwError "Selected domain dependency escapes prefix {i}"
    let ty := b.type.instantiateRev (selectedArgs.extract 0 i)
    if ty.hasMVar || ty.hasLooseBVars then throwError "Invalid selected domain image {i}"
    logInfo m!"SELECTED[{i}]->MAPPED[{j}] name={clip 160 b.name.toString} info={reprStr b.info} binderInfoSame={b.info == mb[j]!.info} {brief ty}"
    report s!"domain[{i}->{j}]" domains[j]! ty
  let mt := mr.instantiateRev symbols
  let st := sr.instantiateRev selectedArgs
  if mt.hasMVar || st.hasMVar || mt.hasLooseBVars || st.hasLooseBVars then
    throwError "Invalid final symbolic image"
  let (mc, ml, mm) ← eqParts mt
  let (sc, sm, se) ← eqParts st
  logInfo m!"MAPPED_EQ carrier={brief mc}; lhs={brief ml}; rhs={brief mm}"
  logInfo m!"SELECTED_EQ carrier={brief sc}; lhs={brief sm}; rhs={brief se}"
  report "equality-carrier" mc sc
  report "intermediate-mappedRHS-selectedLHS" mm sm
  match spine 64 mm [], spine 64 sm [] with
  | some (mh,ma), some (sh,sa) =>
    report "intermediate-spine-head" mh sh
    logInfo m!"INTERMEDIATE_SPINES mappedArgs={ma.length} selectedArgs={sa.length}"
    for i in [:min 32 (min ma.length sa.length)] do
      report s!"intermediate-spine-arg[{i}]" ma.toArray[i]! sa.toArray[i]!
    if ma.length > 32 || sa.length > 32 then logInfo "SPINE_ARGUMENT_REPORT_TRUNCATED_AT_32"
  | _, _ => logInfo "INTERMEDIATE_SPINE_BUDGET_EXHAUSTED"
  logInfo "END lower124-symbolic-v1; domain differences/UNKNOWN do not certify a well-typed selected application or a mathematical mismatch"

end Feit.LowerMappedSelectedExprDiagnosticR11
