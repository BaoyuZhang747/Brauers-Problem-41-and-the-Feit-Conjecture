import Feit.AxiomGate
set_option Elab.async false
set_option stderrAsMessages false

namespace Feit.ReeG4OriginalRadicalApplicationR59.KernelPayloadDiagnostic
open Lean Elab Command

-- Value-backed counters preserve the existing unfiltered stored-value audit.
private abbrev Counts := Array Nat

private def Counts.messageNodes (c : Counts) : Nat := c[0]?.getD 0

private def Counts.lazyCalls (c : Counts) : Nat := c[1]?.getD 0

private def Counts.exprCalls (c : Counts) : Nat := c[2]?.getD 0

private def Counts.constCalls (c : Counts) : Nat := c[3]?.getD 0

private def Counts.otherCalls (c : Counts) : Nat := c[4]?.getD 0

private def Counts.rawNodes (c : Counts) : Nat := c[5]?.getD 0

private def Counts.events (c : Counts) : Nat := c[6]?.getD 0

private def Counts.selected (c : Counts) : Nat := c[7]?.getD 0

private def Counts.nameMatches (c : Counts) : Bool := (c[8]?.getD 0) != 0

private def Counts.messageCut (c : Counts) : Bool := (c[9]?.getD 0) != 0

private def Counts.lazyCut (c : Counts) : Bool := (c[10]?.getD 0) != 0

private def Counts.exprCut (c : Counts) : Bool := (c[11]?.getD 0) != 0

private def Counts.rawCut (c : Counts) : Bool := (c[12]?.getD 0) != 0

private def Counts.depthCut (c : Counts) : Bool := (c[13]?.getD 0) != 0

private def Counts.eventCut (c : Counts) : Bool := (c[14]?.getD 0) != 0

private def Counts.textCut (c : Counts) : Bool := (c[15]?.getD 0) != 0

private def Counts.pathCut (c : Counts) : Bool := (c[16]?.getD 0) != 0

private def Counts.nameCut (c : Counts) : Bool := (c[17]?.getD 0) != 0

private def Counts.nearCut (c : Counts) : Bool := (c[18]?.getD 0) != 0

private def Counts.update (c : Counts)
    (messageNodes : Nat := Counts.messageNodes c)
    (lazyCalls : Nat := Counts.lazyCalls c)
    (exprCalls : Nat := Counts.exprCalls c)
    (constCalls : Nat := Counts.constCalls c)
    (otherCalls : Nat := Counts.otherCalls c)
    (rawNodes : Nat := Counts.rawNodes c)
    (events : Nat := Counts.events c)
    (selected : Nat := Counts.selected c)
    (nameMatches : Bool := Counts.nameMatches c)
    (messageCut : Bool := Counts.messageCut c)
    (lazyCut : Bool := Counts.lazyCut c)
    (exprCut : Bool := Counts.exprCut c)
    (rawCut : Bool := Counts.rawCut c)
    (depthCut : Bool := Counts.depthCut c)
    (eventCut : Bool := Counts.eventCut c)
    (textCut : Bool := Counts.textCut c)
    (pathCut : Bool := Counts.pathCut c)
    (nameCut : Bool := Counts.nameCut c)
    (nearCut : Bool := Counts.nearCut c)
    : Counts :=
  #[messageNodes,
    lazyCalls,
    exprCalls,
    constCalls,
    otherCalls,
    rawNodes,
    events,
    selected,
    if nameMatches then 1 else 0,
    if messageCut then 1 else 0,
    if lazyCut then 1 else 0,
    if exprCut then 1 else 0,
    if rawCut then 1 else 0,
    if depthCut then 1 else 0,
    if eventCut then 1 else 0,
    if textCut then 1 else 0,
    if pathCut then 1 else 0,
    if nameCut then 1 else 0,
    if nearCut then 1 else 0]

private def clip (n : Nat) (s : String) : String :=
  String.ofList (s.toList.take n)

private def line (r : IO.Ref Counts) (s : String) : IO Unit := do
  if s.length > 2048 then r.modify fun c => Counts.update c (textCut := true)
  IO.eprintln (clip 2048 s)
  (← IO.getStderr).flush

-- Inspect only bounded raw application spines. Every examined node is charged
-- to the existing 32768 aggregate raw-node allowance; no reduction or typing.
private def appSpineSummary (e : Expr) (budget depthBudget : Nat) : Nat × String := Id.run do
  let mut current := e
  let mut spent := 0
  let mut args := 0
  let mut finished := false
  let mut head := "unreached"
  let mut headNameCut := false
  while !finished && spent < min 64 (min budget (depthBudget + 1)) do
    spent := spent + 1
    match current with
    | .app f _ =>
      args := args + 1
      current := f
    | .const n _ =>
      let raw := n.toString
      headNameCut := decide (raw.length > 128)
      head := "const:" ++ clip 128 raw
      finished := true
    | .letE n _ _ _ _ =>
      let raw := n.toString
      headNameCut := decide (raw.length > 128)
      head := "letE:" ++ clip 128 raw
      finished := true
    | .forallE n _ _ _ =>
      let raw := n.toString
      headNameCut := decide (raw.length > 128)
      head := "forallE:" ++ clip 128 raw
      finished := true
    | .lam n _ _ _ =>
      let raw := n.toString
      headNameCut := decide (raw.length > 128)
      head := "lam:" ++ clip 128 raw
      finished := true
    | .fvar id =>
      let raw := id.name.toString
      headNameCut := decide (raw.length > 128)
      head := "fvar:" ++ clip 128 raw
      finished := true
    | .bvar i => head := "bvar:" ++ toString i; finished := true
    | .mvar _ => head := "mvar"; finished := true
    | .sort _ => head := "sort"; finished := true
    | .lit _ => head := "lit"; finished := true
    | .mdata _ _ => head := "mdata"; finished := true
    | .proj n i _ =>
      let raw := n.toString
      headNameCut := decide (raw.length > 128)
      head := "proj:" ++ clip 128 raw ++ ":" ++ toString i
      finished := true
  return (spent, s!"head={head},args={args},cut={!finished},nameCut={headNameCut}")

private def htSpineSummary (domain : Expr) (budget depthBudget : Nat) : Nat × String := Id.run do
  let (domainSpent, domainInfo) := appSpineSummary domain budget depthBudget
  let mut spent := domainSpent
  let mut info := "domain[" ++ domainInfo ++ "]"
  if spent >= budget || depthBudget < 1 then return (spent, info ++ ";selectorCut=true")
  spent := spent + 1
  match domain with
  | .app _ rhs =>
    let (rhsSpent, rhsInfo) := appSpineSummary rhs (budget - spent) (depthBudget - 1)
    spent := spent + rhsSpent
    info := info ++ ";lastArg[" ++ rhsInfo ++ "]"
    if budget - spent < 3 || depthBudget < 4 then return (spent, info ++ ";selectorCut=true")
    spent := spent + 1
    match rhs with
    | .app f _ =>
      spent := spent + 1
      match f with
      | .app ff _ =>
        spent := spent + 1
        match ff with
        | .app _ third =>
          let (thirdSpent, thirdInfo) := appSpineSummary third (budget - spent) (depthBudget - 4)
          spent := spent + thirdSpent
          return (spent, info ++ ";lastArgThirdFromLast[" ++ thirdInfo ++ "];selectorCut=false")
        | _ => return (spent, info ++ ";thirdSelector=notApp3;selectorCut=false")
      | _ => return (spent, info ++ ";thirdSelector=notApp2;selectorCut=false")
    | _ => return (spent, info ++ ";thirdSelector=notApp1;selectorCut=false")
  | _ => return (spent, info ++ ";lastArgSelector=notApp;selectorCut=false")

private def scanPayload (r : IO.Ref Counts) (ctx : PPContext) (root : Expr) : IO Unit := do
  let rootKind := match root with
    | .bvar _ => "bvar"
    | .fvar _ => "fvar"
    | .mvar _ => "mvar"
    | .sort _ => "sort"
    | .const _ _ => "const"
    | .app _ _ => "app"
    | .lam _ _ _ _ => "lam"
    | .forallE _ _ _ _ => "forallE"
    | .letE _ _ _ _ _ => "letE"
    | .lit _ => "lit"
    | .mdata _ _ => "mdata"
    | .proj _ _ _ => "proj"
  let prior ← r.get
  let mut visited := (Counts.rawNodes prior)
  let mut events := (Counts.events prior)
  let mut pruned := 0
  let mut mvars := 0
  let mut depthCut := false
  let mut eventCut := false
  let mut pathCut := false
  let mut nameCut := false
  let mut nearCut := false
  let mut htProbeFound := false
  let mut htProbeSpent := 0
  let mut htProbeInfo := "notFound"
  let mut stack : List (Expr × Nat × Nat × String × List String × String × String) :=
    [(root, 0, 0, "payload", [], "", "")]
  while !stack.isEmpty && visited < 32768 do
    let (e, depth, boundDepth, path, nearby, outerSlot, nearestSlot) :: rest := stack | break
    stack := rest
    visited := visited + 1
    if !e.hasFVar then
      pruned := pruned + 1
    else if depth > 512 then
      depthCut := true
    else
      let child := fun (e' : Expr) (part : String) (b : Nat)
          (near : List String) (slot : String) =>
        let chars := (path ++ part).toList
        let suffix := String.ofList (chars.drop (chars.length - 512))
        let outer := if outerSlot.isEmpty && !slot.isEmpty then slot else outerSlot
        let nearest := if slot.isEmpty then nearestSlot else slot
        (e', depth + 1, b, suffix, near, outer, nearest)
      if path.length + 12 > 512 then pathCut := true
      match e with
      | .fvar id =>
        if events < 16 then
          let raw := id.name.toString
          if raw.length > 128 then nameCut := true
          line r s!"REE_REJECTED_FVAR event={events} raw={clip 128 raw} boundDepth={boundDepth} outerSlot={outerSlot} nearestSlot={nearestSlot} pathSuffix={path} near={String.intercalate "/" nearby}"
          events := events + 1
        else
          eventCut := true
      | .app f a =>
        stack := child f ".fn" boundDepth nearby "" ::
          child a ".arg" boundDepth nearby "" :: stack
      | .lam n t b _ | .forallE n t b _ =>
        if !htProbeFound && n == `hT && outerSlot.isEmpty && depth < 512 then
          htProbeFound := true
          let (probeSpent, probeInfo) := htSpineSummary t (32768 - visited) (511 - depth)
          visited := visited + probeSpent
          htProbeSpent := probeSpent
          htProbeInfo := probeInfo
        let name := n.toString
        if name.length > 128 then nameCut := true
        if nearby.length >= 12 then nearCut := true
        let near := (clip 128 name :: nearby).take 12
        stack := child t ".domain" boundDepth nearby ("binder-domain:" ++ clip 128 name) ::
          child b ".body" (boundDepth + 1) near "" :: stack
      | .letE n t v b _ =>
        let name := n.toString
        if name.length > 128 then nameCut := true
        if nearby.length >= 12 then nearCut := true
        let near := (clip 128 name :: nearby).take 12
        stack := child t ".letType" boundDepth nearby ("let-type:" ++ clip 128 name) ::
          child v ".letValue" boundDepth nearby ("let-value:" ++ clip 128 name) ::
          child b ".letBody" (boundDepth + 1) near "" :: stack
      | .mdata _ b => stack := child b ".mdata" boundDepth nearby "" :: stack
      | .proj _ _ b => stack := child b ".proj" boundDepth nearby "" :: stack
      | .mvar _ => mvars := mvars + 1
      | .bvar _ | .sort _ | .const _ _ | .lit _ => pure ()
  let rawCut := !stack.isEmpty
  r.modify fun c => Counts.update c (rawNodes := visited) (events := events) (rawCut := (Counts.rawCut c) || rawCut) (depthCut := (Counts.depthCut c) || depthCut) (eventCut := (Counts.eventCut c) || eventCut) (pathCut := (Counts.pathCut c) || pathCut) (nameCut := (Counts.nameCut c) || nameCut) (nearCut := (Counts.nearCut c) || nearCut)
  line r s!"REE_REJECTED_PAYLOAD rootKind={rootKind} rawHasFVar={root.hasFVar} rawHasMVar={root.hasExprMVar} kernelContextLocals={ctx.lctx.getFVarIds.size} visitedTotal={visited} pruned={pruned} eventsTotal={events} opaqueMVars={mvars} pending={stack.length} rawCut={rawCut} depthCut={depthCut} eventCut={eventCut} htProbeFound={htProbeFound} htProbeSpent={htProbeSpent} htSpine={htProbeInfo} component=UNTAGGED"

private def printers (r : IO.Ref Counts) (allowExpr : Bool) : PPFns := {
  ppExprWithInfos := fun ctx e => do
    let c ← r.get
    if !allowExpr || (Counts.exprCalls c) >= 2 then
      r.modify fun c => Counts.update c (exprCut := true)
    else
      r.modify fun c => Counts.update c (exprCalls := (Counts.exprCalls c) + 1)
      scanPayload r ctx e
    return { fmt := .text "<REE_RAW_EXPR_CAPTURE>", infos := ∅ }
  ppConstNameWithInfos := fun _ n => do
    r.modify fun c => Counts.update c (constCalls := (Counts.constCalls c) + 1) (nameMatches := (Counts.nameMatches c) || n == `Feit.ReeG4OriginalRadicalApplicationR59.original_raw_data)
    return { fmt := .text "<REE_CONST_NAME>", infos := ∅ }
  ppTerm := fun _ _ => do
    r.modify fun c => Counts.update c (otherCalls := (Counts.otherCalls c) + 1)
    return .text "<REE_TERM_NOT_RENDERED>"
  ppLevel := fun _ _ => do
    r.modify fun c => Counts.update c (otherCalls := (Counts.otherCalls c) + 1)
    return .text "<REE_LEVEL_NOT_RENDERED>"
  ppGoal := fun _ _ => do
    r.modify fun c => Counts.update c (otherCalls := (Counts.otherCalls c) + 1)
    return .text "<REE_GOAL_NOT_RENDERED>"
}

private def forceKnown (r : IO.Ref Counts) (ctx : PPContext)
    (f : Option PPContext → BaseIO Dynamic) (allowExpr : Bool) : IO Bool := do
  if (Counts.lazyCalls (← r.get)) >= 8 then
    r.modify fun c => Counts.update c (lazyCut := true)
    return false
  r.modify fun c => Counts.update c (lazyCalls := (Counts.lazyCalls c) + 1)
  let copied : PPContext := { ctx with
    env := ppExt.setState ctx.env (printers r allowExpr)
    opts := (ctx.opts.setBool `pp.raw false).setBool `pp.rawOnError false }
  let dyn ← f (some copied)
  match dyn.get? MessageData with
  | some (.ofFormatWithInfos _) => return true
  | _ => return false

private def inspectMessage (r : IO.Ref Counts) (msg : MessageData) : IO Unit := do
  let mut stack : List (NamingContext × Option MessageDataContext × MessageData) :=
    [({ currNamespace := .anonymous, openDecls := [] }, none, msg)]
  let mut eager := ""
  let mut shapeOK := true
  let mut lazies : Array (PPContext × (Option PPContext → BaseIO Dynamic)) := #[]
  while !stack.isEmpty && (Counts.messageNodes (← r.get)) < 256 do
    let (nc, ctx, md) :: rest := stack | break
    stack := rest
    r.modify fun c => Counts.update c (messageNodes := (Counts.messageNodes c) + 1)
    match md with
    | .withContext ctx' b => stack := (nc, some ctx', b) :: stack
    | .withNamingContext nc' b => stack := (nc', ctx, b) :: stack
    | .nest _ b | .group b | .tagged _ b | .ofOriginatingSyntax _ b =>
      stack := (nc, ctx, b) :: stack
    | .compose a b => stack := (nc, ctx, a) :: (nc, ctx, b) :: stack
    | .ofFormatWithInfos fmt =>
      match fmt.fmt with
      | .text s =>
        if eager.length + s.length > 256 then shapeOK := false
        eager := clip 256 (eager ++ clip 256 s)
      | .line => eager := clip 256 (eager ++ "\n")
      | .nil => pure ()
      | _ => shapeOK := false
    | .ofLazy f _ =>
      if lazies.size < 2 then
        match ctx with
        | some ctx => lazies := lazies.push (MessageData.mkPPContext nc ctx, f)
        | none => shapeOK := false
      else shapeOK := false
    | .ofGoal _ | .ofWidget _ _ | .trace _ _ _ => shapeOK := false
  if !stack.isEmpty then
    r.modify fun c => Counts.update c (messageCut := true)
    shapeOK := false
  if !shapeOK || lazies.size != 2 ||
      eager != "(kernel) declaration has free variables '', expression: \n" then
    return
  let before ← r.get
  r.modify fun c => Counts.update c (nameMatches := false)
  let some first := lazies[0]? | return
  let nameOK ← forceKnown r first.1 first.2 false
  let after ← r.get
  if !nameOK || !(Counts.nameMatches after) || (Counts.constCalls after) != (Counts.constCalls before) + 1 ||
      (Counts.exprCalls after) != (Counts.exprCalls before) || (Counts.otherCalls after) != (Counts.otherCalls before) ||
      (Counts.exprCut after) then
    return
  let some second := lazies[1]? | return
  r.modify fun c => Counts.update c (selected := (Counts.selected c) + 1)
  let exprOK ← forceKnown r second.1 second.2 true
  let final ← r.get
  if !exprOK || (Counts.exprCalls final) != (Counts.exprCalls after) + 1 ||
      (Counts.constCalls final) != (Counts.constCalls after) || (Counts.otherCalls final) != (Counts.otherCalls after) then
    r.modify fun c => Counts.update c (exprCut := true)

elab "ree_capture_rejected_kernel_payload" " in " body:command : command => do
  try
    elabCommand body
  finally
    let messages := (← get).messages.reportedPlusUnreported
    let fm ← getFileMap
    let start? := body.raw.getPos?.map fm.toPosition
    let stop? := body.raw.getTailPos?.map fm.toPosition
    liftM (m := IO) do
      try
        let r ← IO.mkRef (#[] : Counts)
        let mut considered := 0
        let mut rangeMissing := false
        for idx in [:min 16 messages.size] do
          if (Counts.selected (← r.get)) > 0 then break
          considered := considered + 1
          let msg := messages.get! idx
          if msg.severity == .error then
            match start?, stop? with
            | some start, some stop =>
              let afterStart := msg.pos.line > start.line ||
                (msg.pos.line == start.line && msg.pos.column >= start.column)
              let beforeStop := msg.pos.line < stop.line ||
                (msg.pos.line == stop.line && msg.pos.column <= stop.column)
              if afterStart && beforeStop then inspectMessage r msg.data
            | _, _ => rangeMissing := true
        let c ← r.get
        line r s!"REE_REJECTED_SUMMARY messages={messages.size} considered={considered} messagesCut={decide (messages.size > 16)} rangeMissing={rangeMissing} selected={(Counts.selected c)} messageNodes={(Counts.messageNodes c)} lazyCalls={(Counts.lazyCalls c)} exprCalls={(Counts.exprCalls c)} constCalls={(Counts.constCalls c)} otherCalls={(Counts.otherCalls c)} rawNodes={(Counts.rawNodes c)} events={(Counts.events c)} messageCut={(Counts.messageCut c)} lazyCut={(Counts.lazyCut c)} exprCut={(Counts.exprCut c)} rawCut={(Counts.rawCut c)} depthCut={(Counts.depthCut c)} eventCut={(Counts.eventCut c)} textCut={(Counts.textCut c)} pathCut={(Counts.pathCut c)} nameCut={(Counts.nameCut c)} nearCut={(Counts.nearCut c)} originalErrorsPreserved=true component=UNTAGGED"
      catch _ =>
        IO.eprintln "REE_REJECTED_DIAGNOSTIC_EXCEPTION originalErrorsPreserved=true"
        (← IO.getStderr).flush

end Feit.ReeG4OriginalRadicalApplicationR59.KernelPayloadDiagnostic


namespace Feit.ReeG4OriginalRadicalApplicationR59.KernelPayloadDiagnostic
open Lean Elab Command
/- Synthetic raw syntax only; no theorem or well-typedness claim. -/
run_cmd do
  let env ← getEnv
  liftM (m := IO) do
    let r ← IO.mkRef (#[] : Counts)
    let missing := Expr.fvar ⟨`ree_spine_missing⟩
    let zero := Expr.sort .zero
    let closure := Expr.letE `controlDict zero missing zero false
    let mut instanceTerm := closure
    for _ in [:7] do instanceTerm := Expr.app instanceTerm zero
    let mut rhs := Expr.const `HPow.hPow []
    for arg in [zero, zero, zero, instanceTerm, zero, zero] do rhs := Expr.app rhs arg
    let domain := Expr.app (Expr.app (Expr.app (.const `Eq []) zero) zero) rhs
    let root := Expr.forallE `hT domain zero .default
    let (_, actual) := htSpineSummary domain 32768 512
    let expected := "domain[head=const:Eq,args=3,cut=false,nameCut=false];lastArg[head=const:HPow.hPow,args=6,cut=false,nameCut=false];lastArgThirdFromLast[head=letE:controlDict,args=7,cut=false,nameCut=false];selectorCut=false"
    unless actual == expected do throw (IO.userError "REE_SPINE_CONTROL_SHAPE_FAILURE")
    scanPayload r { env := env } root
    unless Counts.events (← r.get) == 1 do throw (IO.userError "REE_SPINE_CONTROL_EVENT_FAILURE")
    line r "REE_SPINE_CONTROL_COMPLETE checkedActualShape=true"
end Feit.ReeG4OriginalRadicalApplicationR59.KernelPayloadDiagnostic
