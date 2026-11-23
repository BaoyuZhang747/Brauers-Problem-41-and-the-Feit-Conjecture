import Feit.AxiomGate
import Feit.OddDOriginalRegularPairFactorizationR69

/-! Bounded raw stored let-value locator. Diagnostic only, zero audit credit. -/
open Lean Elab Command
set_option Elab.async false
namespace Feit.RegularPairTraceRawValueDiagnosticR69

private def clip (s : String) : String := String.ofList (s.toList.take 480)

private def splitApp : Nat → Expr → Nat → Nat → Expr × Nat × Nat × Bool
  | 0, e, arity, used => (e, arity, used, true)
  | fuel+1, .app f _, arity, used => splitApp fuel f (arity+1) (used+1)
  | _+1, e, arity, used => (e, arity, used+1, false)

private def label : Expr → String
  | .const n _ => clip s!"const:{n}"
  | .lam .. => "lambda"
  | .letE .. => "let"
  | .forallE .. => "forall"
  | .bvar i => s!"bvar:{i}"
  | .fvar .. => "fvar"
  | .mvar .. => "mvar"
  | .sort .. => "sort"
  | .lit .. => "literal"
  | .mdata .. => "metadata"
  | .proj .. => "projection"
  | .app .. => "application"

run_cmd do
  let target := `Feit.OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization
  let provider := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.chart_trace_cayley
  let info ← getConstInfo target
  let some value := info.value? (allowOpaque := true) | throwError "Missing exact stored target VALUE"
  let flags := #[info.type.hasSorry, info.type.hasSyntheticSorry, info.type.hasMVar,
    info.type.hasFVar, value.hasSorry, value.hasSyntheticSorry, value.hasMVar, value.hasFVar]
  logInfo m!"FEIT_TRACE_RAW_FLAGS {flags} diagnosticOnly=true"
  unless flags.all (fun b => !b) do throwError "Bad exact stored TYPE/VALUE"
  let mut current := value
  let mut charged : Nat := 0
  let mut outer : Nat := 0
  let mut lets : Nat := 0
  let mut selected : Option Expr := none
  let mut stop := false
  let mut reason := "outerCut"
  while outer < 512 && charged < 65536 && !stop do
    outer := outer+1
    charged := charged+1
    match current with
    | .lam _ _ b _ | .mdata _ b => current := b
    | .letE n _ v b _ =>
      lets := lets+1
      let (h, arity, used, cut) := splitApp (min 512 (65536-charged)) v 0 0
      charged := charged+used
      logInfo (clip s!"FEIT_TRACE_RAW_LET outer={outer} letIndex={lets} name={n} valueHead={label h} arity={arity} headCut={cut}")
      if n == `hTraceRadical then
        selected := some v
        stop := true
        reason := "selectedObservedPrintedLet"
      else if cut || lets >= 16 then
        stop := true
        reason := if cut then "letHeadCut" else "letCountCut"
      else current := b
    | _ =>
      stop := true
      reason := "unexpectedOuterConstructor"
  logInfo m!"FEIT_TRACE_RAW_OUTER reason={reason} visits={outer} lets={lets} selected={selected.isSome} charged={charged}"
  match selected with
  | none =>
    logInfo "FEIT_TRACE_RAW_END selected=false noAbsenceOrAcceptance=true"
  | some localValue =>
    let mut pending := #[localValue]
    let mut memo : Std.HashSet ExprStructEq := {}
    let mut found := false
    let mut scanPops : Nat := 0
    while !pending.isEmpty && charged < 65536 && !found do
      let e := pending.back!
      pending := pending.pop
      charged := charged+1
      scanPops := scanPops+1
      let key : ExprStructEq := ⟨e⟩
      if memo.contains key then continue
      memo := memo.insert key
      if e.isConstOf provider then found := true
      else
        match e with
        | .app f a => pending := pending.push a |>.push f
        | .lam _ t b _ | .forallE _ t b _ => pending := pending.push t |>.push b
        | .letE _ t v b _ => pending := pending.push t |>.push v |>.push b
        | .mdata _ b | .proj _ _ b => pending := pending.push b
        | _ => pure ()
    logInfo m!"FEIT_TRACE_RAW_END selected=true providerPositive={found} scanPops={scanPops} charged={charged} pending={pending.size} capped={charged == 65536 && !pending.isEmpty} noAbsenceOrAcceptance=true"

end Feit.RegularPairTraceRawValueDiagnosticR69
