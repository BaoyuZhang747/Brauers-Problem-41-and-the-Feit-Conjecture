import Feit.CharacterFieldMultiplicityR12
import Lean

/-! WORK diagnostic only. Elaborate the exact partial helper application in the
original typed telescope, WITHOUT its hc argument. Separately elaborate the
already-passed core hc without an expected type. Inspect inferred raw syntax.
Elaboration performs its ordinary inference and conversion, but the diagnostic
never invokes isDefEq, whnf, reduction, or the failed complete application.
UNKNOWN output is retained; no mathematical conclusion or cause is inferred. -/
open Lean Elab Command Meta
namespace Feit.CharacterModelPartialApplicationDiagnosticR12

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

private def dump (label : String) (e : Expr) (chars : Nat) : TermElabM Unit := do
  logInfo m!"HEAD {label}: {headText e}; cached_hash={e.hash}"
  if bounded 2048 [(0,e)] then
    let text := reprStr e
    logInfo m!"RAW {label}: status={if text.length ≤ chars then "COMPLETE" else "UNKNOWN_TEXT_BUDGET"}; total_chars={text.length}; {clip chars text}"
  else
    logInfo m!"RAW {label}: UNKNOWN_NODE_DEPTH_OR_METADATA_BUDGET"

private def parts (label : String) (e : Expr) : TermElabM Unit := do
  match spine 64 e [] with
  | some (h, as) =>
    dump (label ++ ".head") h 1500
    logInfo m!"SPINE {label}: arguments={as.length}"
    for (a,i) in as.zipIdx do
      if i < 24 then dump (label ++ s!".arg[{i}]") a 6000
    if as.length > 24 then logInfo m!"UNKNOWN_ARGUMENT_BUDGET {label}"
  | none => logInfo m!"UNKNOWN_SPINE_BUDGET {label}"

private def equalityParts (label : String) (e : Expr) : TermElabM Unit := do
  match spine 8 e [] with
  | some (.const n _, [ty,lhs,rhs]) =>
    if n != ``Eq then throwError "Expected raw Eq at {label}"
    dump (label ++ ".carrier") ty 6000
    parts (label ++ ".lhs") lhs
    parts (label ++ ".rhs") rhs
  | _ => throwError "Expected raw three-argument Eq at {label}"

noncomputable section
open Representation CharacterFieldMultiplicityR12
variable {G : Type} [Group G] [Fintype G]
variable (k : IntermediateField ℚ ℂ) (χ : Irr G) (hχ : χ.field ≤ k)
  {ι : Type} [Fintype ι] [DecidableEq ι]
variable (R : Representation k G (ι → k)) [IsIrreducible R]
  (hm : multiplicity k χ R = 1)

run_cmd runTermElabM fun xs => Term.withoutErrToSorry do
  logInfo "SCHEMA character-model-partial-application-v1; same typed local context; no hc supplied to partial helper"
  logInfo "LIMITS default compiler budgets; tree2048/depth64; spine64/arguments24; whole32000/argument6000chars; hashes non-cryptographic"
  if xs.size != 12 then throwError "Unexpected original telescope size: {xs.size}"
  for (x,i) in xs.zipIdx do
    let d ← getFVarLocalDecl x
    logInfo m!"LOCAL[{i}]: name={d.userName}; id={x.fvarId!.name}; binderInfo={reprStr d.binderInfo}"
  let partialApp ← Term.elabTermAndSynthesize (← `(term|
    CharacterFieldMultiplicityR12.irreducible_of_irr_character (V := ι → ℂ) χ
      (coordinateScalarExtension k.subtype R))) none
  let actual ← Term.elabTermAndSynthesize (← `(term|
    CharacterFieldMultiplicityR12.character_eq_of_multiplicity_one k χ hχ R hm)) none
  if partialApp.hasMVar || partialApp.hasLooseBVars || actual.hasMVar || actual.hasLooseBVars then
    throwError "Unresolved expression after synthesis"
  parts "partial.application" partialApp
  parts "actual.core_application" actual
  let partialType ← instantiateMVars (← inferType partialApp)
  let actualType ← instantiateMVars (← inferType actual)
  if partialType.hasMVar || partialType.hasLooseBVars || actualType.hasMVar || actualType.hasLooseBVars then
    throwError "Unresolved inferred type"
  dump "partial.inferred_type" partialType 32000
  dump "actual.inferred_type" actualType 32000
  let .forallE nm expected result bi := partialType |
    throwError "Expected raw remaining hc binder; no normalization attempted"
  logInfo m!"REMAINING: name={nm}; binderInfo={reprStr bi}"
  equalityParts "expected.hc" expected
  equalityParts "actual.hc" actualType
  logInfo m!"RESULT_HEAD: {headText result}"
  logInfo "END character-model-partial-application-v1; raw syntax only, no equality/cost/model acceptance"

end

end Feit.CharacterModelPartialApplicationDiagnosticR12
