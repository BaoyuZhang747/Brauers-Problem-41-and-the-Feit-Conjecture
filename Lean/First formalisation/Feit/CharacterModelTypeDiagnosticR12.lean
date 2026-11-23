import Feit.CharacterFieldMultiplicityR12
import Lean

/-! WORK diagnostic only: exact stored types and raw symbolic substitution.
No failed theorem application, instance synthesis, reduction, normalization,
type inference or definitional-equality test is performed. Raw differences do
not establish a mathematical mismatch or a cause of the earlier timeout.
All expression visits, depths and emitted text are bounded; UNKNOWN is retained. -/
open Lean Elab Command
namespace Feit.CharacterModelTypeDiagnosticR12

private def clip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n)

private def spine : Nat → Expr → List Expr → Option (Expr × List Expr)
  | 0, _, _ => none
  | n+1, .app f a, as => spine n f (a :: as)
  | _+1, e, as => some (e, as)

private def headText (e : Expr) : String :=
  match spine 64 e [] with
  | some (.const n us, as) =>
      s!"const={clip 320 n.toString} universes={clip 640 (reprStr us)} argc={as.length}"
  | some (.fvar f, as) => s!"symbol={clip 320 f.name.toString} argc={as.length}"
  | some (.bvar i, as) => s!"bvar={i} argc={as.length}"
  | some (_, as) => s!"nonconstant-head argc={as.length}"
  | none => "UNKNOWN:spine-budget"

-- Counts tree visits, including repeated DAG nodes. A complete result certifies
-- only these raw traversal bounds, never well-typedness or definitional equality.
private def bounded : Nat → List (Nat × Expr) → Bool
  | _, [] => true
  | 0, _ => false
  | fuel+1, (depth,e) :: rest =>
    if depth > 64 then false else
    let add := fun x => (depth+1,x)
    match e with
    | .app f a => bounded fuel (add f :: add a :: rest)
    | .lam _ t b _ | .forallE _ t b _ => bounded fuel (add t :: add b :: rest)
    | .letE _ t v b _ => bounded fuel (add t :: add v :: add b :: rest)
    | .proj _ _ b => bounded fuel (add b :: rest)
    | .mdata .. | .mvar .. => false
    | _ => bounded fuel rest

private def dump (label : String) (e : Expr) (chars : Nat) : CommandElabM Unit := do
  logInfo m!"HEAD {label}: {headText e}; cached_hash={e.hash}"
  if bounded 2048 [(0,e)] then
    let text := reprStr e
    logInfo m!"RAW {label}: status={if text.length ≤ chars then "COMPLETE" else "UNKNOWN_TEXT_BUDGET"}; total_chars={text.length}; {clip chars text}"
  else
    logInfo m!"RAW {label}: UNKNOWN_NODE_DEPTH_OR_METADATA_BUDGET"

private structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  deriving Inhabited

private def peel : Nat → Expr → Array Binder → Except String (Array Binder × Expr)
  | 0, _, _ => .error "telescope budget"
  | fuel+1, .forallE nm ty body bi, bs => peel fuel body (bs.push ⟨nm,ty,bi⟩)
  | _+1, .letE .., _ => .error "unexpected telescope let"
  | _+1, e, bs => .ok (bs,e)

private def parts (label : String) (e : Expr) : CommandElabM Unit := do
  match spine 64 e [] with
  | some (h, as) =>
    dump (label ++ ".head") h 1500
    logInfo m!"SPINE {label}: arguments={as.length}"
    for (a,i) in as.zipIdx do
      if i < 24 then dump (label ++ s!".arg[{i}]") a 6000
    if as.length > 24 then logInfo m!"UNKNOWN_ARGUMENT_BUDGET {label}"
  | none => logInfo m!"UNKNOWN_SPINE_BUDGET {label}"

private def equalityParts (label : String) (e : Expr) : CommandElabM Unit := do
  match spine 8 e [] with
  | some (.const n _, [ty,lhs,rhs]) =>
    if n != ``Eq then throwError "Expected raw Eq at {label}"
    dump (label ++ ".carrier") ty 6000
    parts (label ++ ".lhs") lhs
    parts (label ++ ".rhs") rhs
  | _ => throwError "Expected raw three-argument Eq at {label}"

run_cmd do
  logInfo "SCHEMA character-model-stored-types-v1; symbolic placeholders are untyped; no application/reduction/defeq"
  logInfo "LIMITS four declarations; telescope64; tree2048/depth64; whole type32000chars; argument6000chars; cached hashes non-cryptographic"
  let names := #[``Feit.CharacterFieldMultiplicityR12.character_eq_of_multiplicity_one,
    ``Feit.CharacterFieldMultiplicityR12.irreducible_of_irr_character,
    ``Feit.coordinateScalarExtension, ``Representation.character]
  let env ← getEnv
  for name in names do
    let some info := env.find? name | throwError "Missing exact target {name}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError "Stored type is not closed: {name}"
    let .ok (bs,result) := peel 64 info.type #[] | throwError "Unexpected telescope: {name}"
    logInfo m!"DECL {name}: levelParams={reprStr info.levelParams}; binders={bs.size}"
    dump (name.toString ++ ".full_type") info.type 32000
    let symbols := (Array.range bs.size).map fun i => mkFVar ⟨Name.num name i⟩
    for i in [:bs.size] do
      let b := bs[i]!
      if b.type.looseBVarRange > i then throwError "Domain escapes prefix: {name}:{i}"
      let ty := b.type.instantiateRev (symbols.extract 0 i)
      logInfo m!"BINDER {name}[{i}]: name={b.name}; info={reprStr b.info}; {headText ty}"
      if b.info == .instImplicit then parts (name.toString ++ s!".instance[{i}]") ty
      if name == ``Feit.CharacterFieldMultiplicityR12.irreducible_of_irr_character && b.name == `hc then
        equalityParts "generic.hc.symbolic" ty
    let target := result.instantiateRev symbols
    if target.hasMVar || target.hasLooseBVars then throwError "Invalid symbolic target: {name}"
    if name == ``Feit.CharacterFieldMultiplicityR12.character_eq_of_multiplicity_one then
      equalityParts "actual.character_equality.symbolic" target
  logInfo "END character-model-stored-types-v1; omitted/UNKNOWN output is not full-type acceptance or a mathematical mismatch"

end Feit.CharacterModelTypeDiagnosticR12
