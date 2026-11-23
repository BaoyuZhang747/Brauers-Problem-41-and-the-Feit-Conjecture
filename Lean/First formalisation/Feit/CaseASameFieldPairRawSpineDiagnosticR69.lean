import Feit.AxiomGate
import Feit.OddDOriginalY1CaseASameFieldPairR68

/-! Read-only raw continuation locator. No mathematical or audit acceptance.
All cuts and unexpected shapes are terminal diagnostic states. -/
open Lean Elab Command
set_option Elab.async false
namespace Feit.CaseASameFieldPairRawSpineDiagnosticR69

private def clip (s : String) : String := String.ofList (s.toList.take 480)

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

private def splitApp : Nat → Expr → Array Expr → Nat → Expr × Array Expr × Nat × Bool
  | 0, e, args, used => (e, args.reverse, used, true)
  | fuel+1, .app f a, args, used => splitApp fuel f (args.push a) (used+1)
  | _+1, e, args, used => (e, args.reverse, used+1, false)

run_cmd do
  let target := `Feit.OddDOriginalY1CaseASameFieldPairR68.original_same_selected_case_A_field_pair
  let literal := `Feit.OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits
  let info ← getConstInfo target
  let some value := info.value? (allowOpaque := true) | throwError "Missing exact target VALUE"
  let flags := #[info.type.hasSorry, info.type.hasSyntheticSorry, info.type.hasMVar,
    info.type.hasFVar, value.hasSorry, value.hasSyntheticSorry, value.hasMVar, value.hasFVar]
  logInfo m!"FEIT_SPINE_FLAGS {flags} diagnosticOnly=true"
  unless flags.all (fun b => !b) do throwError "Bad exact stored TYPE/VALUE"
  let mut current := value
  let mut pops : Nat := 0
  let mut outer : Nat := 0
  let mut outerDone := false
  while outer < 512 && !outerDone do
    outer := outer+1
    pops := pops+1
    match current with
    | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => current := b
    | _ => outerDone := true
  logInfo m!"FEIT_SPINE_OUTER visits={outer} complete={outerDone} head={label current}"
  let mut stopped := !outerDone
  let mut reason := if outerDone then "stepCut" else "outerCut"
  let mut steps : Nat := 0
  let mut positive := false
  while steps < 128 && pops < 4096 && !stopped do
    steps := steps+1
    pops := pops+1
    match current with
    | .lam _ _ b _ | .mdata _ b =>
      logInfo m!"FEIT_SPINE_STEP {steps} descendBody kind={label current}"
      current := b
    | .letE _ _ v b _ =>
      let (h, args, used, cut) := splitApp (min 512 (4096-pops)) v #[] 0
      pops := pops+used
      let hit := !cut && h.isConstOf literal
      positive := positive || hit
      logInfo (clip s!"FEIT_SPINE_STEP {steps} letValue head={label h} arity={args.size} headCut={cut} literalHead={hit}")
      current := b
      if cut then
        stopped := true
        reason := "letHeadCut"
    | .app .. =>
      let (h, args, used, cut) := splitApp (min 512 (4096-pops)) current #[] 0
      pops := pops+used
      let hit := !cut && h.isConstOf literal
      positive := positive || hit
      logInfo (clip s!"FEIT_SPINE_STEP {steps} head={label h} arity={args.size} headCut={cut} literalHead={hit}")
      if cut then
        stopped := true
        reason := "applicationHeadCut"
      else if (h.isConstOf ``Exists.casesOn || h.isConstOf ``And.casesOn) && args.size >= 2 then
        for index in #[args.size-2, args.size-1] do
          let (ah, aa, au, acut) := splitApp (min 512 (4096-pops)) args[index]! #[] 0
          pops := pops+au
          let ahit := !acut && ah.isConstOf literal
          positive := positive || ahit
          logInfo (clip s!"FEIT_SPINE_ARGUMENT step={steps} index={index} head={label ah} arity={aa.size} headCut={acut} literalHead={ahit}")
          if acut then
            stopped := true
            reason := "argumentHeadCut"
        unless stopped do
          let next := args.back!
          match next with
          | .lam .. => current := next
          | _ =>
            stopped := true
            reason := "unexpectedContinuationShape"
      else
        stopped := true
        reason := "unexpectedApplicationHead"
    | _ =>
      logInfo m!"FEIT_SPINE_STEP {steps} stop kind={label current}"
      stopped := true
      reason := "terminalRawConstructor"
  if pops >= 4096 then reason := "totalPopCut"
  logInfo m!"FEIT_SPINE_END reason={reason} steps={steps} chargedPops={pops} literalPositive={positive} noAbsenceOrAcceptance=true"

end Feit.CaseASameFieldPairRawSpineDiagnosticR69
