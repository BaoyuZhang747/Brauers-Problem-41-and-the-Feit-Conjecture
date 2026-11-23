import Feit.ReeG4OriginalRawOrdinaryR58
import Feit.ReeG4OriginalFactorReversalR59
import Feit.TrialityOriginalPrimaryAmbientR51
import Feit.TrialityOriginalPrimarySchemeSourceR50
import Feit.TrialityOriginalNormalTranslationR50
import Feit.TrialityOriginalFullCentralizerR58
import Feit.EvenDOriginalProductTraceR58
import Feit.EvenDOriginalProductCommonR58
import Feit.EvenDOriginalBDRContractionR58
import Feit.FiniteModelFixedPowerR12
import Feit.CategoricalSkewAmbientActionR8
import Feit.CategoricalSkewAmbientCommutationR8
import Feit.CategoricalSkewRadicalActionR8
import Feit.HomogeneousSkewOriginalPointCovarianceR8
import Feit.HomogeneousSkewOriginalSemidirectR8
import Feit.GroupSchemeProductNormalizerR8

/-! One original Ree G4 radical comparison application.
The actual corrected endomorphism, rational conjugator, original character
and original dual parameter are fixed throughout. Constant geometry/action,
both model traces, product parameter/centralizer and the uniform sign are
constructed; the existing Raw consumer is called once.

The precise published inputs apply only to the designated original ambient
duality, its Levi restriction, complete normalized torus families and SAME
Published operators. The originalSeries interpretation is uniform and does
not assume any selected character membership. No actual-model inhabitant,
source registration or manuscript conclusion is certified by this source.
This first integrated WORK has not been installed or compiled. -/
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

noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical BigOperators
namespace Feit.ReeG4OriginalRadicalApplicationR59
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeConjugatedFixedInclusionR12 CyclicAutomorphismAmbient
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8
open ExceptionalProperLeviOriginalConclusionR34
open AlgebraicHomogeneousQuotientStatementR8
open OriginalBDRActualTorusDataR57 OriginalBDRDesignatedSourceR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

private theorem ree_translation_action_at
    (k : Type) [Field k]
    {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    (i : U ⟶ G) (j : V ⟶ G)
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G U i)
    (R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G V j)
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G
      (GroupSchemeIntersectionR8.group k i j)
      (GroupSchemeIntersectionR8.inclusion k i j))
    (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ho : W.quotientMap ≫ orbit = Limits.prod.lift Q.quotientMap R.quotientMap)
    (F : End G) (u : U ⟶ V) (hu : i ≫ F = u ≫ j)
    {N M N' M' : Type} [Group N] [Group M] [Group N'] [Group M']
    (a : N →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (b : M →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (s : M → Aut U) (t : M → Aut V)
    (hs : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b m) (s m).hom)
    (ht : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := j) (b m) (t m).hom)
    (haF : ∀ n, a n ≫ F.hom.hom = a n)
    (hbF : ∀ m, b m ≫ F.hom.hom = b m)
    (a' : N' →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (b' : M' →* (AlgebraicSchemeActionR8.base k ⟶ G.X))
    (s' : M' → Aut U) (t' : M' → Aut V)
    (hs' : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (b' m) (s' m).hom)
    (ht' : ∀ m, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := j) (b' m) (t' m).hom)
    (haF' : ∀ n, a' n ≫ F.hom.hom = a' n)
    (hbF' : ∀ m, b' m ≫ F.hom.hom = b' m)
    (n : N) (m : M) (n' : N') (m' : M')
    (hA : a n = a' n') (hB : b m = b' m') :
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a b s t hs ht haF hbF (n,m) =
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a' b' s' t' hs' ht' haF' hbF' (n',m') := by
  apply Aut.ext
  apply HomogeneousLangDiagramActionR8.hom_ext k Q R F u hu orbit
  · unfold HomogeneousLangTranslationActionR8.action
    rw [HomogeneousLangDiagramActionR8.action_toOrbit,
      HomogeneousLangDiagramActionR8.action_toOrbit]
    apply congrArg (fun f : W.quotient ⟶ W.quotient =>
      HomogeneousLangFiberR8.toOrbit k Q R F u hu orbit ≫ f)
    apply HomogeneousQuotientDescentR8.hom_ext k W W.quotient
    change W.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k W (a n) (b m)
          (GroupSchemeIntersectionNormalizerR8.automorphism k i j
            (b m) (s m) (t m) (hs m) (ht m)).hom
          (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j
            (b m) (s m) (t m) (hs m) (ht m)) =
      W.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k W (a' n') (b' m')
          (GroupSchemeIntersectionNormalizerR8.automorphism k i j
            (b' m') (s' m') (t' m') (hs' m') (ht' m')).hom
          (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j
            (b' m') (s' m') (t' m') (hs' m') (ht' m'))
    rw [HomogeneousQuotientTranslationsR8.translate_fac,
      HomogeneousQuotientTranslationsR8.translate_fac, hA, hB]
  · rw [HomogeneousLangTranslationActionR8.action_toQuotient,
      HomogeneousLangTranslationActionR8.action_toQuotient]
    apply congrArg (fun f : Q.quotient ⟶ Q.quotient =>
      HomogeneousLangFiberR8.toQuotient k Q R F u hu orbit ≫ f)
    apply HomogeneousQuotientDescentR8.hom_ext k Q Q.quotient
    change Q.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k Q (a n) (b m) (s m).hom (hs m) =
      Q.quotientMap ≫ HomogeneousQuotientTranslationsR8.translate
        k Q (a' n') (b' m') (s' m').hom (hs' m')
    rw [HomogeneousQuotientTranslationsR8.translate_fac,
      HomogeneousQuotientTranslationsR8.translate_fac, hA, hB]

private def ree_identity_locus_point (k : Type) [Field k]
    {G H J : Grp (Over (Spec (CommRingCat.of k)))}
    (i : H ⟶ G) (j : J ⟶ G)
    (Q : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G H i)
    (R : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G J j)
    (W : AlgebraicHomogeneousQuotientStatementR8.QuotientData k G (pullback i j)
      (pullback.fst i j ≫ i))
    (F : G ⟶ G) (step : H ⟶ J) (hstep : i ≫ F = step ≫ j) :
    base k ⟶ HomogeneousLangFiberR8.locus k Q R F step hstep
      (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R W) :=
  HomogeneousLangFiberR8.lift k Q R F step hstep
    (HomogeneousQuotientIntersectionMapR8.orbit k i j Q R W) (base k)
    ((1 : base k ⟶ G.X) ≫ W.quotientMap)
    ((1 : base k ⟶ G.X) ≫ Q.quotientMap) (by
      rw [Category.assoc, HomogeneousQuotientIntersectionMapR8.orbit_square,
        Category.assoc, HomogeneousLangFiberR8.graphMap_quotient]
      simp only [prod.comp_lift, ← Category.assoc, MonObj.one_comp])

/-- Nonemptiness of the SAME published model, eliminating its existing
locus isomorphism with the model and quotient data abstract. -/
private theorem ree_published_model_nonempty
    {F k : Type} [Field F] [Fintype F] [Field k] [Algebra F k]
    [IsAlgClosed k] [Algebra.IsAlgebraic F k]
    (hBackground : AlgebraicFppfBackgroundR56.Statement)
    (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
    (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
    (B : Model F k)
    (Q : QuotientData k B.G B.U (B.iU ≫ B.iP))
    (R : QuotientData k B.G B.J B.j)
    (W : QuotientData k B.G (pullback (B.iU ≫ B.iP) B.j)
      (pullback.fst (B.iU ≫ B.iP) B.j ≫ (B.iU ≫ B.iP)))
    (Published : PublishedSource (F := F) (K := k))
    (hSource : ConstructionInput Published) :
    Nonempty (Published.variety B Q).obj.left := by
  obtain ⟨eY, _heY⟩ := EvenDOriginalBDRLocusR57.model_locus_iso
    (F := F) (K := k) hBackground hDescent hOrbit B Q R W Published hSource
  let pointY : base k ⟶ (Published.variety B Q).obj :=
    ree_identity_locus_point k (B.iU ≫ B.iP) B.j Q R W
      B.sigma B.step B.imageFactorization.symm ≫ eY.hom
  exact ⟨pointY.left (Classical.choice (inferInstance : Nonempty (PrimeSpectrum k)))⟩

private theorem ree_normalizes_of_equiv_point
    {k : Type} [Field k]
    {G H : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G)
    {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (pointOld : A → (base k ⟶ G.X)) (pointNew : B → (base k ⟶ G.X))
    (c : A → CategoryTheory.Aut H)
    (hpoint : ∀ a : A, pointNew (e a) = pointOld a)
    (hc : ∀ a : A, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (pointOld a) (c a).hom)
    (m : B) : HomogeneousQuotientTranslationsR8.Normalizes k
      (i := i) (pointNew m) (c (e.symm m)).hom := by
  have hp : pointNew m = pointOld (e.symm m) :=
    (congrArg pointNew (e.apply_symm_apply m)).symm.trans (hpoint (e.symm m))
  exact Eq.mpr (congrArg
    (fun b : base k ⟶ G.X =>
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := i) b (c (e.symm m)).hom) hp) (hc (e.symm m))

private theorem ree_lower_tuple_normalizes
    {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
    (D : Data k) (F : End D.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (E : ParabolicData (F := F0) D F hQuotient)
    (i : E.M ⟶ D.G) [Mono i.hom.hom]
    (hF : E.sigmaM ≫ i = i ≫ F)
    (h : base k ⟶ D.G.X) (hf : pointEnd k F h = h)
    (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
    (reePsi : MulAut (fixedPoints k F))
    (hL : Subgroup.map reePsi.toMonoidHom
      (conjugatedFixedMap k i E.sigmaM F hF h hf).range =
      (conjugatedFixedMap k i E.sigmaM F hF h hf).range)
    (wordLength : ℕ)
    (hReeGeneratorPoint : ∀ x : fixedPoints k F,
      (fixedPoints k F).subtype x ≫ D.psi.hom.hom =
        (fixedPoints k F).subtype (reePsi x))
    (l : (conjugatedFixedMap k i E.sigmaM F hF h hf).range) :
    GroupSchemeImageNormalizerR8.innerHom k
      (CyclicEndomorphismFixedR8.product D.G (wordLength + 1))
      (HomogeneousSkewOriginalPointCovarianceR8.tuple k wordLength D.G D.psi
        (fixedPoints k F).subtype l.val) ∈
      SchemeAutomorphismNormalizerR8.normalizer
        (SkewEndomorphismNaturalityR8.productMap D.i (wordLength + 1)) := by
  let reeL := (conjugatedFixedMap k i E.sigmaM F hF h hf).range
  let reeC := Subgroup.zpowers reePsi
  let reeC0 : reeC := ⟨reePsi, Subgroup.mem_zpowers reePsi⟩
  let reePG := CyclicEndomorphismFixedR8.product D.G (wordLength + 1)
  let reeInc := SkewEndomorphismNaturalityR8.productMap D.i (wordLength + 1)
  let reeEta := (fixedPoints k F).subtype
  let reeTuple := HomogeneousSkewOriginalPointCovarianceR8.tuple
    k wordLength D.G D.psi reeEta
  have hReeLowerPower (x : fixedPoints k F) (hx : x ∈ reeL) (n : ℕ) :
      (reePsi ^ n) x ∈ reeL := by
    induction n with
    | zero => simpa only [pow_zero, MulAut.one_apply] using hx
    | succ n ih =>
      rw [pow_succ', MulAut.mul_apply]
      have hstable : reeL.map reePsi.toMonoidHom = reeL := hL
      rw [← hstable]
      exact ⟨(reePsi ^ n) x, ih, rfl⟩

  have hReeTupleCoordinate (x : fixedPoints k F) (a : Fin (wordLength + 1)) :
      GroupSchemeProductNormalizerR8.pointProjection
        k (Fin (wordLength + 1)) (fun _ => D.G) a (reeTuple x) =
        ((reePsi ^ a.val) x).val := by
    exact (HomogeneousSkewOriginalPointCovarianceR8.tuple_coordinate
      k wordLength D.G D.psi reeEta x a).trans
        (HomogeneousSkewOriginalPointCovarianceR8.power_point
          k D.G D.psi reeEta reeC.subtype reeC0 hReeGeneratorPoint x a.val)

  have hReeLowerNormalizes (l : reeL) :
      GroupSchemeImageNormalizerR8.innerHom k reePG (reeTuple l.val) ∈
        SchemeAutomorphismNormalizerR8.normalizer reeInc := by
    let lm (a : Fin (wordLength + 1)) : reeL :=
      ⟨(reePsi ^ a.val) l.val, hReeLowerPower l.val l.property a.val⟩
    let eL := ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
      D F hQuotient E i hF h hf
    let c (a : Fin (wordLength + 1)) :=
      EvenDOriginalLeviRadicalActionR57.leviRadical
        (F := F0) (K := k) D F hQuotient E (eL (lm a))
    refine ⟨FiniteProductAutomorphismActionR8.automorphism
      (fun _ : Fin (wordLength + 1) => D.U) c, ?_⟩
    apply (GroupSchemeImageNormalizerR8.normalizes_iff_square
      k reeInc (reeTuple l.val) _).mp
    change HomogeneousQuotientTranslationsR8.Normalizes k
      (i := HomogeneousQuotientFiniteProductR8.inclusion k
        (Fin (wordLength + 1)) (fun _ => D.G) (fun _ => D.U) (fun _ => D.i))
      (reeTuple l.val)
      (FiniteProductAutomorphismActionR8.automorphism
        (fun _ : Fin (wordLength + 1) => D.U) c).hom
    apply GroupSchemeProductNormalizerR8.normalizes
    intro a
    have hp := ReeOriginalNormalizedOrdinaryR58.original_lower_point
      D F hQuotient E i hF h hf hLevi (lm a)
    have hn := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := F0) (K := k) D F hQuotient E (eL (lm a))
    rw [hReeTupleCoordinate]
    change HomogeneousQuotientTranslationsR8.Normalizes k (i := D.i)
      (lm a).val.val (c a).hom
    rw [← hp]
    exact hn

  exact hReeLowerNormalizes l

variable {F0 k : Type} [Field F0] [Fintype F0] [Field k] [Algebra F0 k]
  [IsAlgClosed k] [Algebra.IsAlgebraic F0 k] [CharP k 2]
  (D : Data k) (F : End D.G)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
  (E : ParabolicData (F := F0) D F hQuotient)
  (i : E.M ⟶ D.G) [Mono i.hom.hom]
  (hF : E.sigmaM ≫ i = i ≫ F)
  (h : base k ⟶ D.G.X) (hf : pointEnd k F h = h)
  (wordLength : ℕ) (hpower : D.psi ^ (wordLength + 1) = F)
  [Fintype (fixedPoints k F)]
  (phi : MulAut (fixedPoints k F)) (chi : Irr (fixedPoints k F))
  (hL : Subgroup.map
    ((phi ^ (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))).toMonoidHom)
    (MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf)) =
    MonoidHom.range (conjugatedFixedMap k i E.sigmaM F hF h hf))
  (P : PublishedSource (F := F0) (K := k))

local instance originalLowerFinite : Finite (fixedPoints k E.sigmaM) := E.finiteLower

ree_capture_rejected_kernel_payload in
set_option cleanup.letToHave false in
set_option linter.unusedSectionVars false in
set_option maxHeartbeats 800000 in
/-- The constant radical comparison at the SAME original Ree parameter,
followed by one retained original Raw consumer. All published-domain clauses
are uniform on the fixed actual construction and precede selected use. -/
theorem original_raw_data
  (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
  (hLevi : E.iM ≫ E.iP = conjugatedInclusion k i h)
  (hBackground : AlgebraicFppfBackgroundR56.Statement)
  (hDescent : AlgebraicFppfSchemeDescentStatementR56.Statement)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
  (hSource : ConstructionInput P)
  (C : PublishedCompactSupport k 2) (ell : CoefficientPrime 2)
  (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
  (hOrdinary : OrdinaryInput P C) (hInt : IntegerTraceInput C)
  (sigmaBase : End D.G) (hSigmaCommute : Commute F sigmaBase)
  (hSigmaDomain : FiniteModelSteinbergR11.Domain F0 k D.G sigmaBase)
  (hPhi : phi = FiniteModelFixedActionR12.fixedAut k D.G F0
    sigmaBase F hSigmaCommute hSigmaDomain)
  (hSelectedScheme : D.psi = sigmaBase ^
    (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)))
  (hWordLength : wordLength + 1 = Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  (correctionPoint : base k ⟶ D.G.X) (psiL : End E.M)
  (hLang : h⁻¹ * pointEnd k D.psi h = correctionPoint)
  (hCorrectedLevi : psiL ≫ i =
    i ≫ (GroupSchemeInnerEndR12.innerEnd k D.G correctionPoint * D.psi))
  (hpowerL : psiL ^ (wordLength + 1) = E.sigmaM)
  (Aconst : Feit.EvenDOriginalProductModelsR58.ImageParabolics
    D (Fin (wordLength + 1)) (fun _ => 0) E.M (E.iM ≫ E.iP))
  (Avary : Feit.EvenDOriginalProductModelsR58.ImageParabolics
    D (Fin (wordLength + 1)) (fun a => a.val) E.M (E.iM ≫ E.iP))
  (hProdReductive : Feit.GeneralReductiveDLSourceR57.Reductive k
    (∏ᶜ fun _ : Fin (wordLength + 1) => D.G))
  (hConstParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k (∏ᶜ Aconst.P))
  (hVaryParabolic : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k (∏ᶜ Avary.P))
  (hProdLevi : Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety k
    (∏ᶜ fun _ : Fin (wordLength + 1) => E.M))
  (hConstComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
    (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Aconst hQuotient).quotient)
  (hVaryComplete : Feit.GeneralReductiveDLSourceR57.CompleteQuotient
    (Feit.EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
  (hConstRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
    (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      Aconst.P (fun _ => D.U) Aconst.iU))
  (hVaryRadical : Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
    (Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      Avary.P
      (fun a : Fin (wordLength + 1) => (Feit.EvenDTrialityVaryingImagesR55.image D a.val).J)
      Avary.iU))
  (hProdPositive : Feit.FiniteModelSteinbergR11.Domain F0 k
    (∏ᶜ fun _ : Fin (wordLength + 1) => D.G)
    (Feit.HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (wordLength + 1))
      (fun _ => D.G) (fun _ => D.G)
      (Feit.HomogeneousQuotientSkewWordR8.predecessor wordLength)
      (Feit.HomogeneousQuotientSkewWordR8.ambientStep
        k wordLength D.G (Iso.refl D.G) D.psi)))
  (Vconst : Grp (Over (Spec (CommRingCat.of k))))
  (jconst : Vconst ⟶ (∏ᶜ fun _ : Fin (wordLength + 1) => D.G))
  (hjconst : IsClosedImmersion jconst.hom.hom.left)
  (qImage : (∏ᶜ fun _ : Fin (wordLength + 1) => D.U) ⟶ Vconst)
  (hImageSquare : qImage ≫ jconst =
    Feit.HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
      (fun _ => D.G) (fun _ => D.U) (fun _ => D.i) ≫
        Feit.SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (wordLength + 1))
  (hImageInjective : Function.Injective qImage.hom.hom.left.appTop)

  -- Fixed actual original dual group and its toral Levi, with corrected positive
  -- dual endomorphisms. No inverse isogeny or triality graph automorphism appears.
  (GstarScheme LstarScheme : Grp (Over (Spec (CommRingCat.of k))))
  (iLstar : LstarScheme ⟶ GstarScheme) [Mono iLstar.hom.hom]
  (psiGstar FStar : End GstarScheme) (psiLstar FLstar : End LstarScheme)
  (hRestrictStar : psiLstar ≫ iLstar = iLstar ≫ psiGstar)
  (hFstar : FLstar ≫ iLstar = iLstar ≫ FStar)
  (hDualPowerG : psiGstar ^ (wordLength + 1) = FStar)
  (hDualPower : psiLstar ^ (wordLength + 1) = FLstar)
  (sOriginal : fixedPoints k FStar)
  (hOriginalCentralizer :
    Subgroup.centralizer ({sOriginal.val} : Set (base k ⟶ GstarScheme.X)) =
      (Feit.GroupSchemeNormTransportR12.pointMap k iLstar).range)

  -- These are the designated two dual parabolic Models corresponding to the
  -- primal constant/varying products. Actual root/coroot correspondence and
  -- common Levi identification are mandatory fixed-source domains, not proved
  -- by declaring these binders. The full dictionary is attached after reeB0/B1.
  (B0star B1star : Feit.GeneralReductiveDLSourceR57.Model F0 k)
  (dualCommon : Feit.OriginalBDRDesignatedSourceR57.CommonParabolics B0star B1star)
  (eStarG : B0star.G ≅ Feit.CyclicEndomorphismFixedR8.product GstarScheme (wordLength + 1))
  (eStar : B0star.M ≅ Feit.CyclicEndomorphismFixedR8.product LstarScheme (wordLength + 1))
  (hStarG : B0star.sigma ≫ eStarG.hom = eStarG.hom ≫
    Feit.TrialityOriginalDualCycleR51.dualPhi
      k wordLength GstarScheme (1 : Aut GstarScheme) psiGstar)
  (hStar : B0star.sigmaM ≫ eStar.hom = eStar.hom ≫
    Feit.TrialityOriginalDualCycleR51.dualPhi
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar)
  (hStarInclusion : (B0star.iM ≫ B0star.iP) ≫ eStarG.hom =
    eStar.hom ≫ Feit.HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (wordLength + 1)) (fun _ => GstarScheme) (fun _ => LstarScheme) (fun _ => iLstar))
  (hPsiGeometric : Function.Bijective (pointEnd k psiGstar))
  (hOriginalPrimeToTwo : ∃ n : ℕ, 0 < n ∧ Nat.Coprime n 2 ∧ sOriginal.val ^ n = 1)
  (hCentralizerCriterion : TrialityOriginalFullCentralizerR58.GeometricCentralizerCriterion B0star 2) :
  let reePsi := phi ^ (orderOf phi /
    Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))
  let reeL := (conjugatedFixedMap k i E.sigmaM F hF h hf).range
  let reeN := CyclicAutomorphismAmbient.normal reePsi
  let reeH := CyclicLiftQuotientR14.carrier reePsi reeL 1
  let hReeLeviSquare : psiL ≫ (E.iM ≫ E.iP) = (E.iM ≫ E.iP) ≫ D.psi := by
    rw [hLevi]
    exact GroupSchemeConjugatedFixedInclusionR12.conjugatedInclusion_intertwines
      k i psiL D.psi correctionPoint h hLang hCorrectedLevi
  let reeLeviInclusion := E.iM ≫ E.iP

  let reeB0 := Feit.EvenDOriginalProductModelsR58.constantProductModel (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Aconst hQuotient hProdReductive hConstParabolic hProdLevi hConstComplete
    hConstRadical hProdPositive
    Vconst jconst hjconst qImage hImageSquare hImageInjective

  let reeB1 := Feit.EvenDOriginalProductModelsR58.varyingProductModel (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
    hVaryRadical hProdPositive

  let reePrimal := Feit.EvenDOriginalProductCommonR58.commonParabolics (F := F0)
    D wordLength E.M reeLeviInclusion psiL hReeLeviSquare F E.sigmaM hpower hpowerL
    Aconst Avary hQuotient hProdReductive hConstParabolic hVaryParabolic
    hProdLevi hConstComplete hVaryComplete hConstRadical hVaryRadical
    hProdPositive Vconst jconst hjconst qImage hImageSquare hImageInjective
  let hReeUpperPower : D.psi ^ (wordLength + 1) = F ≫ (Iso.refl D.G).hom :=
    hpower.trans (Category.comp_id F).symm
  let hReeLowerPowerScheme :
      psiL ^ (wordLength + 1) = E.sigmaM ≫ (Iso.refl E.M).hom :=
    hpowerL.trans (Category.comp_id E.sigmaM).symm

  -- B0's sigma and sigmaM are literally these predecessor/ambientStep maps.
  -- Iso.refl is used exactly as in the accepted ProductModels constructor.
  let reeFactorUpper : fixedPoints k F ≃* fixedPoints k reeB0.sigma :=
    HomogeneousSkewFixedPointsR8.fixedIso k wordLength D.G
      (Iso.refl D.G) D.psi F hReeUpperPower
  let reeFactorLower : fixedPoints k E.sigmaM ≃* fixedPoints k reeB0.sigmaM :=
    HomogeneousSkewFixedPointsR8.fixedIso k wordLength E.M
      (Iso.refl E.M) psiL E.sigmaM hReeLowerPowerScheme
  let reeRangeLower := ReeG4OriginalRawOrdinaryR58.lowerCoordinates reePsi reeL hL
  let reeOriginalLower := ReeOriginalNormalizedOrdinaryR58.originalLowerEquiv
    D F hQuotient E i hF h hf
  let reeUpperCoordinates : reeN ≃* fixedPoints k reeB0.sigma :=
    (CyclicAutomorphismAmbient.normalEquiv reePsi).symm.trans reeFactorUpper
  let reeLowerCoordinates : reeN.subgroupOf reeH ≃* fixedPoints k reeB0.sigmaM :=
    (reeRangeLower.trans reeOriginalLower).trans reeFactorLower
  let reeStarPoint := GroupSchemeNormTransportR12.pointMap k iLstar
  let reeDualLevi := reeStarPoint.range
  let hReeStarInjective : Function.Injective reeStarPoint := by
    intro x y hxy
    exact (cancel_mono iLstar.hom.hom).mp hxy
  let reeTD : (base k ⟶ LstarScheme.X) ≃* reeDualLevi :=
    MonoidHom.ofInjective hReeStarInjective
  let reeDualAmbient := MulEquiv.refl (base k ⟶ GstarScheme.X)
  let reeFD := GroupSchemeFixedPointActionR8.pointEnd k FStar

  let hReeTD_F (y : base k ⟶ LstarScheme.X) :
      (reeTD (pointEnd k FLstar y)).val = reeFD (reeTD y).val := by
    change reeStarPoint (pointEnd k FLstar y) = reeFD (reeStarPoint y)
    exact GroupSchemeNormTransportR12.point_intertwines
      k iLstar FLstar FStar hFstar y
  let hReeLeviCoordinates (y : base k ⟶ LstarScheme.X) :
      reeDualAmbient (GroupSchemeNormTransportR12.pointMap k iLstar y) =
        (reeTD y).val := by
    exact (MonoidHom.ofInjective_apply hReeStarInjective).symm

  let hReeParameterInLevi : sOriginal.val ∈ reeDualLevi := by
    change sOriginal.val ∈ (GroupSchemeNormTransportR12.pointMap k iLstar).range
    rw [← hOriginalCentralizer]
    exact Subgroup.mem_centralizer_singleton_iff.mpr rfl
  let reeT0 : reeDualLevi := ⟨sOriginal.val, hReeParameterInLevi⟩
  let hReeT0Fixed : reeFD reeT0.val = reeT0.val := sOriginal.property
  let reeFactorCoordinates := reeRangeLower.trans reeOriginalLower
  let reePiL : fixedPoints k reeB0.sigmaM ≃* fixedPoints k E.sigmaM :=
    reeFactorLower.symm

  let hReeSPointValue : reeStarPoint (reeTD.symm reeT0) = sOriginal.val :=
    MonoidHom.apply_ofInjective_symm hReeStarInjective reeT0
  let hReeSPointFixed : pointEnd k FLstar (reeTD.symm reeT0) = reeTD.symm reeT0 := by
    apply hReeStarInjective
    exact (GroupSchemeNormTransportR12.point_intertwines
      k iLstar FLstar FStar hFstar (reeTD.symm reeT0)).trans
        ((congrArg (pointEnd k FStar) hReeSPointValue).trans
          (sOriginal.property.trans hReeSPointValue.symm))
  let reeSFactor : fixedPoints k FLstar := ⟨reeTD.symm reeT0, hReeSPointFixed⟩

  let hReeDualReturn : FLstar = TrialityOriginalRotatedPointsR51.originalF
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar := by
    change FLstar = (psiLstar ^ (wordLength + 1) : End LstarScheme)
    exact hDualPower.symm
  let reeFactorCast := MulEquiv.subgroupCongr
    (congrArg (fixedPoints k) hReeDualReturn)
  let reeCycleFixed := TrialityOriginalDualCycleR51.fixedEquiv
    k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar
    (by
      change (𝟙 LstarScheme) ≫ psiLstar = psiLstar ≫ (𝟙 LstarScheme)
      simp only [Category.id_comp, Category.comp_id])
  let reeStarTo := FiniteModelFixedInclusionR12.fixedMap k eStar.hom
    B0star.sigmaM
    (TrialityOriginalDualCycleR51.dualPhi
      k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar) hStar
  let reePiStar : fixedPoints k B0star.sigmaM →* fixedPoints k FLstar :=
    reeFactorCast.symm.toMonoidHom.comp
      (reeCycleFixed.symm.toMonoidHom.comp reeStarTo)
  ∀ [instGmComm : IsCommMonObj (Gm k).X]
    (unitCoordinates : UnitCoordinates k) (rootsID : RootsOfUnityIdentification k 2)
    (Tbase TbaseStar : Grp (Over (Spec (CommRingCat.of k))))
    [instTbaseComm : IsCommMonObj Tbase.X] [instTbaseStarComm : IsCommMonObj TbaseStar.X]
    (iTbase : Tbase ⟶ reeB0.M) (iTbaseStar : TbaseStar ⟶ B0star.M)
    (RootIndex DualRootIndex : Type) [instFiniteRootIndex : Finite RootIndex]
    [instFiniteDualRootIndex : Finite DualRootIndex]
    (hPrimalLeviReductive : Reductive k reeB0.M)
    (hDualLeviReductive : Reductive k B0star.M)
    (hPrimalBaseTorus : MaximalTorus (iTbase ≫ reeB0.iM ≫ reeB0.iP))
    (hDualBaseTorus : MaximalTorus (iTbaseStar ≫ B0star.iM ≫ B0star.iP))
    (sigmaT : End Tbase) (sigmaTstar : End TbaseStar)
    (hStableT : sigmaT ≫ iTbase = iTbase ≫ reeB0.sigmaM)
    (hStableTstar : sigmaTstar ≫ iTbaseStar = iTbaseStar ≫ B0star.sigmaM)
    (actualRoots : DualRootData unitCoordinates
      (iTbase ≫ reeB0.iM ≫ reeB0.iP) (iTbaseStar ≫ B0star.iM ≫ B0star.iP)
      RootIndex DualRootIndex)
    (hFrobeniusTranspose : ∀ c : Characters k Tbase,
      actualRoots.delta (Additive.ofMul (sigmaT ≫ Additive.toMul c)) =
        Additive.ofMul (Additive.toMul (actualRoots.delta c) ≫ sigmaTstar))
    (hFirstParabolics : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) reeB0.iP ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) B0star.iP)
    (hSecondParabolics : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) (reeB1.iP ≫ reePrimal.upper.hom) ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) (B1star.iP ≫ dualCommon.upper.hom))
    (hCommonLevi : ∀ a : RootIndex,
      RootIn (actualRoots.primal.groups a) (reeB0.iM ≫ reeB0.iP) ↔
        RootIn (actualRoots.dual.groups (actualRoots.roots a)) (B0star.iM ≫ B0star.iP))
    (productTori : TorusFamily F0 k iTbase iTbaseStar
      reeB0.sigmaM B0star.sigmaM actualRoots.delta 2)
    (Tfactor TfactorStar : Grp (Over (Spec (CommRingCat.of k))))
    [instTfactorStarComm : IsCommMonObj TfactorStar.X]
    (iFactor : Tfactor ⟶ E.M) (iFactorStar : TfactorStar ⟶ LstarScheme)
    (factorDelta : Characters k Tfactor ≃+ Cocharacters k TfactorStar)
    (factorTori : TorusFamily F0 k iFactor iFactorStar E.sigmaM FLstar factorDelta 2)
    (originalSeries : fixedPoints k FStar → Set (Irr (fixedPoints k E.sigmaM)))
    (hOriginalSeries : ∀ s : fixedPoints k FLstar,
      originalSeries (FiniteModelFixedInclusionR12.fixedMap k iLstar FLstar FStar hFstar s) =
        rationalSeries P unitCoordinates 2 rootsID factorDelta factorTori s),
  let dict : OriginalBDRDesignatedSourceR57.CommonDualDictionary
      reeB0 reeB1 B0star B1star unitCoordinates Tbase TbaseStar
      iTbase iTbaseStar RootIndex DualRootIndex 2 :=
    { primal := reePrimal
      dual := dualCommon
      primalLeviReductive := hPrimalLeviReductive
      dualLeviReductive := hDualLeviReductive
      primalTorus := hPrimalBaseTorus
      dualTorus := hDualBaseTorus
      sigmaT := sigmaT
      sigmaTstar := sigmaTstar
      stableT := hStableT
      stableTstar := hStableTstar
      roots := actualRoots
      frobeniusTranspose := hFrobeniusTranspose
      firstParabolics := hFirstParabolics
      secondParabolics := hSecondParabolics
      commonLevi := hCommonLevi
      tori := productTori }
  let reeSeries : Set (Irr (reeN.subgroupOf reeH)) := fun theta =>
    originalSeries sOriginal
      (VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta)
  let reeInduction := ReeG4OriginalRawOrdinaryR58.originalInduction
    D F hQuotient E i hF h hf wordLength hpower phi chi hL P
  ∀ (hTaylor88 : ∀ s : fixedPoints k B0star.sigmaM,
      PrimeToPSemisimple 2 s → ∀ beta : Irr (fixedPoints k E.sigmaM),
      rationalSeries P unitCoordinates 2 rootsID factorDelta factorTori (reePiStar s) beta ↔
        rationalSeries P unitCoordinates 2 rootsID dict.roots.delta dict.tori s
          (VirtualFiberProduct.pullbackIrr reePiL beta))
    (hNormalComparisonDomain : ∀ s : fixedPoints k B0star.sigmaM,
      ∀ Q0 : QuotientData k reeB0.G reeB0.U (reeB0.iU ≫ reeB0.iP),
      ∀ Q1 : QuotientData k reeB1.G reeB1.U (reeB1.iU ≫ reeB1.iP),
        NormalComparisonInput P C unitCoordinates rootsID reeB0 reeB1 B0star B1star
          Tbase TbaseStar iTbase iTbaseStar RootIndex DualRootIndex dict s Q0 Q1)
    (hNatDimension0 : ∀ Q : QuotientData k reeB0.G reeB0.U (reeB0.iU ≫ reeB0.iP),
      let Y := (P.variety reeB0 Q).obj
      LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
        ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
    (hNatDimension1 : ∀ Q : QuotientData k reeB1.G reeB1.U (reeB1.iU ≫ reeB1.iP),
      let Y := (P.variety reeB1 Q).obj
      LocallyOfFiniteType Y.hom → QuasiCompact Y.hom → Nonempty Y.left →
        ∃ d : ℕ, topologicalKrullDim Y.left = (d : WithBot ℕ∞))
    (sign : ℕ) (fieldExponent : ℕ) (hFieldPositive : 0 < fieldExponent)
    (hT : Nat.card (fixedPoints k E.sigmaM) = Nat.pow (Nat.pow 2 fieldExponent - 1) 2)
    (hS : Nat.card (fixedPoints k F) =
      Nat.pow (Nat.pow 2 fieldExponent) 12 * (Nat.pow (Nat.pow 2 fieldExponent) 6 + 1) *
        (Nat.pow (Nat.pow 2 fieldExponent) 4 - 1) *
        (Nat.pow (Nat.pow 2 fieldExponent) 3 + 1) * (Nat.pow 2 fieldExponent - 1))
    (hSigned : ∃! theta : Irr (reeN.subgroupOf reeH), theta ∈ reeSeries ∧
      ∀ n, normalCharacter reePsi chi n =
        ((-1 : cyclotomicClosure)^sign * reeInduction theta.closureValue n : ℂ))
    (hSeries : ∀ (a : reeH) (theta : Irr (reeN.subgroupOf reeH)), theta ∈ reeSeries →
      Irr.domainConjugate (conjugationAction (reeN.subgroupOf reeH) a) theta ∈ reeSeries)
    (hCovariance : ∀ (a : reeH) (theta : Irr (reeN.subgroupOf reeH)), theta ∈ reeSeries → ∀ n : reeN,
      reeInduction (Irr.domainConjugate (conjugationAction (reeN.subgroupOf reeH) a) theta).closureValue n =
        reeInduction theta.closureValue (conjugationAction reeN a.val n))
    (hGalois : ∀ theta : Irr (reeN.subgroupOf reeH), theta ∈ reeSeries →
      ∀ (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (n : reeN),
        reeInduction (fun m => tau (theta.closureValue m)) n =
          tau (reeInduction theta.closureValue n)),
    RawOriginalData phi chi reeL k 2 := by
  run_tac do
    let reeGoals ← Lean.Elab.Tactic.getGoals
    let reeMCtx ← Lean.getMCtx
    liftM (m := IO) do
      let reeCut := fun (n : Nat) (s : String) => String.ofList (s.toList.take n)
      match reeGoals with
      | [] => IO.eprintln "REE_INITIAL_LOCALS status=no_goal"
      | reeGoal :: _ =>
        match reeMCtx.findDecl? reeGoal with
        | none =>
          IO.eprintln (reeCut 2048 s!"REE_INITIAL_LOCALS status=missing_goal goal={reeCut 128 reeGoal.name.toString}")
        | some reeDecl =>
          let reeIds := reeDecl.lctx.getFVarIds
          let reeDeclLimit := min 96 reeIds.size
          let mut reeRoots : Array (Lean.Expr × Nat × String × String × String × Nat) := #[]
          let mut reeDeclsFound := 0
          let mut reeDeclLookupMissing := 0
          let mut reeHiddenValues := 0
          let mut reeVisibleValues := 0
          let mut reeNameCut := decide (reeGoal.name.toString.length > 128)
          for reeI in [:reeDeclLimit] do
            let reeId := reeIds[reeI]!
            match reeDecl.lctx.find? reeId with
            | none => reeDeclLookupMissing := reeDeclLookupMissing + 1
            | some reeLocal =>
              reeDeclsFound := reeDeclsFound + 1
              let reeRaw := reeLocal.fvarId.name.toString
              let reeUser := reeLocal.userName.toString
              if reeRaw.length > 128 || reeUser.length > 128 then reeNameCut := true
              let reeOwner := reeCut 128 reeRaw
              let reeLabel := reeCut 128 reeUser
              reeRoots := reeRoots.push (reeLocal.type, 512, "decl_type", reeOwner, reeLabel, reeLocal.index)
              match reeLocal.value? with
              | some reeValue =>
                reeVisibleValues := reeVisibleValues + 1
                reeRoots := reeRoots.push (reeValue, 512, "decl_visible_value", reeOwner, reeLabel, reeLocal.index)
              | none =>
                if reeLocal.isLet true then reeHiddenValues := reeHiddenValues + 1
          reeRoots := reeRoots.push (reeDecl.type, 8192, "target", reeCut 128 reeGoal.name.toString, "target", 0)
          IO.eprintln (reeCut 2048 s!"REE_INITIAL_LOCALS status=present goal={reeCut 128 reeGoal.name.toString} declarations_total={reeIds.size} declarations_cap=96 declarations_selected={reeDeclLimit} declarations_found={reeDeclsFound} declaration_lookup_missing={reeDeclLookupMissing} declarations_skipped={reeIds.size - reeDeclLimit} visible_values={reeVisibleValues} hidden_nondep_values_excluded={reeHiddenValues} roots={reeRoots.size} aggregate_cap=106496 local_root_cap=512 target_cap=8192")
          let mut reeTotal := 0
          let mut reePruned := 0
          let mut reeKnown := 0
          let mut reeMissing := 0
          let mut reeEvents := 0
          let mut reeCutsPrinted := 0
          let mut reeRootsComplete := 0
          let mut reeRootsCut := 0
          let mut reeRootsNotStarted := 0
          let mut reeRootsPruned := 0
          let mut reeMVarRoots := 0
          let mut reeDepthCut := false
          let mut reeOutputCut := false
          let mut reeBinderCut := false
          let mut reeCutLabelsTruncated := false
          let mut reeOrdinal := 0
          for (reeRoot, reeFuel, reeComponent, reeOwner, reeUser, reeIndex) in reeRoots do
            let reeRootHasFVar := reeRoot.hasFVar
            let reeRootHasMVar := reeRoot.hasExprMVar
            if reeRootHasMVar then reeMVarRoots := reeMVarRoots + 1
            IO.eprintln (reeCut 2048 s!"REE_INITIAL_ROOT_FLAGS ordinal={reeOrdinal} component={reeComponent} owner_index={reeIndex} hasFVar={reeRootHasFVar} hasExprMVar={reeRootHasMVar} node_cap={reeFuel}")
            let mut reeStack : List (Lean.Expr × Nat × String × List String) :=
              [(reeRoot, 0, "root", [])]
            let mut reeVisited := 0
            let mut reeRootDepthCut := false
            while !reeStack.isEmpty && reeVisited < reeFuel && reeTotal < 106496 do
              match reeStack with
              | [] => pure ()
              | (reeExpr, reeDepth, reePath, reeNames) :: reeRest =>
                reeStack := reeRest
                reeVisited := reeVisited + 1
                reeTotal := reeTotal + 1
                if !reeExpr.hasFVar then
                  reePruned := reePruned + 1
                else if reeDepth > 512 then
                  reeRootDepthCut := true
                  reeDepthCut := true
                else
                  match reeExpr with
                  | .fvar reeId =>
                    match reeDecl.lctx.find? reeId with
                    | some _ => reeKnown := reeKnown + 1
                    | none =>
                      reeMissing := reeMissing + 1
                      if reeEvents < 16 then
                        let reeRaw := reeId.name.toString
                        let reeDisplay := (reeId.name.replacePrefix `_uniq `_fvar).toString
                        if reeRaw.length > 128 || reeDisplay.length > 128 then reeNameCut := true
                        let reeLine := s!"REE_INITIAL_MISSING_FVAR ordinal={reeOrdinal} component={reeComponent} owner_index={reeIndex} owner={reeOwner} user={reeUser} raw={reeCut 128 reeRaw} display={reeCut 128 reeDisplay} depth={reeDepth} near={String.intercalate "," reeNames} path={reePath}"
                        if reeLine.length > 2048 then reeOutputCut := true
                        IO.eprintln (reeCut 2048 reeLine)
                        reeEvents := reeEvents + 1
                      else
                        reeOutputCut := true
                  | .app reeFn reeArg =>
                    reeStack := (reeFn, reeDepth + 1, reePath ++ "/app.fn", reeNames) ::
                      (reeArg, reeDepth + 1, reePath ++ "/app.arg", reeNames) :: reeStack
                  | .lam reeName reeType reeBody _ =>
                    let reeFull := reeName.toString
                    if reeFull.length > 128 then reeNameCut := true
                    if reeNames.length ≥ 12 then reeBinderCut := true
                    let reeLabel := "lam:" ++ reeCut 128 reeFull
                    let reeNear := (reeLabel :: reeNames).take 12
                    reeStack := (reeType, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".type", reeNear) ::
                      (reeBody, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".body", reeNear) :: reeStack
                  | .forallE reeName reeType reeBody _ =>
                    let reeFull := reeName.toString
                    if reeFull.length > 128 then reeNameCut := true
                    if reeNames.length ≥ 12 then reeBinderCut := true
                    let reeLabel := "forall:" ++ reeCut 128 reeFull
                    let reeNear := (reeLabel :: reeNames).take 12
                    reeStack := (reeType, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".type", reeNear) ::
                      (reeBody, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".body", reeNear) :: reeStack
                  | .letE reeName reeType reeValue reeBody reeNondep =>
                    let reeFull := reeName.toString
                    if reeFull.length > 128 then reeNameCut := true
                    if reeNames.length ≥ 12 then reeBinderCut := true
                    let reeLabel := s!"let:{reeCut 128 reeFull}:nondep={reeNondep}"
                    let reeNear := (reeLabel :: reeNames).take 12
                    reeStack := (reeType, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".type", reeNear) ::
                      (reeValue, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".value", reeNear) ::
                      (reeBody, reeDepth + 1, reePath ++ "/" ++ reeLabel ++ ".body", reeNear) :: reeStack
                  | .mdata _ reeBody =>
                    reeStack := (reeBody, reeDepth + 1, reePath ++ "/mdata.body", reeNames) :: reeStack
                  | .proj reeTypeName reeIndex reeBody =>
                    let reeFull := reeTypeName.toString
                    if reeFull.length > 128 then reeNameCut := true
                    let reeLabel := s!"proj:{reeCut 128 reeFull}:{reeIndex}"
                    reeStack := (reeBody, reeDepth + 1, reePath ++ "/" ++ reeLabel, reeNames) :: reeStack
                  | .bvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => pure ()
            if reeVisited == 0 then reeRootsNotStarted := reeRootsNotStarted + 1
            if !reeRootHasFVar && reeVisited > 0 then reeRootsPruned := reeRootsPruned + 1
            let reeFuelCut := !reeStack.isEmpty
            if reeFuelCut || reeRootDepthCut then
              reeRootsCut := reeRootsCut + 1
              if reeCutsPrinted < 16 then
                let reeLine := s!"REE_INITIAL_ROOT_CUT ordinal={reeOrdinal} component={reeComponent} owner_index={reeIndex} owner={reeOwner} user={reeUser} visited={reeVisited} cap={reeFuel} pending={reeStack.length} fuel_cut={reeFuelCut} depth_cut={reeRootDepthCut} aggregate_limit_reached={decide (reeTotal ≥ 106496)}"
                if reeLine.length > 2048 then reeOutputCut := true
                IO.eprintln (reeCut 2048 reeLine)
                reeCutsPrinted := reeCutsPrinted + 1
              else
                reeCutLabelsTruncated := true
            else
              reeRootsComplete := reeRootsComplete + 1
            reeOrdinal := reeOrdinal + 1
          IO.eprintln (reeCut 2048 s!"REE_INITIAL_LOCALS_SUMMARY roots={reeRoots.size} roots_complete={reeRootsComplete} roots_pruned={reeRootsPruned} roots_cut={reeRootsCut} roots_not_started={reeRootsNotStarted} visited={reeTotal} aggregate_cap=106496 aggregate_limit_reached={decide (reeTotal ≥ 106496)} pruned_subtrees={reePruned} known_fvar_occurrences={reeKnown} missing_fvar_occurrences={reeMissing} missing_events={reeEvents} cut_labels={reeCutsPrinted} cut_labels_truncated={reeCutLabelsTruncated} depth_truncated={reeDepthCut} output_truncated={reeOutputCut} name_truncated={reeNameCut} nearby_binders_truncated={reeBinderCut} roots_with_mvars={reeMVarRoots} hidden_nondep_values_excluded={reeHiddenValues} declarations_skipped={reeIds.size - reeDeclLimit} declaration_lookup_missing={reeDeclLookupMissing}")
      (← IO.getStderr).flush
  intro reePsi reeL reeN reeH hReeLeviSquare reeLeviInclusion reeB0
    reeB1 reePrimal hReeUpperPower hReeLowerPowerScheme reeFactorUpper reeFactorLower reeRangeLower
    reeOriginalLower reeUpperCoordinates reeLowerCoordinates reeStarPoint reeDualLevi hReeStarInjective reeTD
    reeDualAmbient reeFD hReeTD_F hReeLeviCoordinates hReeParameterInLevi reeT0 hReeT0Fixed
    reeFactorCoordinates reePiL hReeSPointValue hReeSPointFixed reeSFactor hReeDualReturn reeFactorCast
    reeCycleFixed reeStarTo reePiStar instGmComm unitCoordinates rootsID Tbase
    TbaseStar instTbaseComm instTbaseStarComm iTbase iTbaseStar RootIndex DualRootIndex
    instFiniteRootIndex instFiniteDualRootIndex hPrimalLeviReductive hDualLeviReductive hPrimalBaseTorus hDualBaseTorus sigmaT
    sigmaTstar hStableT hStableTstar actualRoots hFrobeniusTranspose hFirstParabolics hSecondParabolics
    hCommonLevi productTori Tfactor TfactorStar instTfactorStarComm iFactor iFactorStar
    factorDelta factorTori originalSeries hOriginalSeries dict reeSeries reeInduction
    hTaylor88 hNormalComparisonDomain hNatDimension0 hNatDimension1 sign fieldExponent hFieldPositive
    hT hS hSigned hSeries hCovariance hGalois

  let reeC := Subgroup.zpowers reePsi
  let reeC0 : reeC := ⟨reePsi, Subgroup.mem_zpowers reePsi⟩
  let reeKernel : Subgroup reeC := ⊥
  let reeKernelAction : reeKernel →* Aut D.G := 1
  let reePG := CyclicEndomorphismFixedR8.product D.G (wordLength + 1)
  let reePU := CyclicEndomorphismFixedR8.product D.U (wordLength + 1)
  let reeInc := SkewEndomorphismNaturalityR8.productMap D.i (wordLength + 1)
  let reePhi := HomogeneousQuotientProductNaturalityR8.groupMap
    k (Fin (wordLength + 1)) (fun _ => D.G) (fun _ => D.G)
    (HomogeneousQuotientSkewWordR8.predecessor wordLength)
    (HomogeneousQuotientSkewWordR8.ambientStep k wordLength D.G (Iso.refl D.G) D.psi)
  have hReePhi : reePhi =
      SkewGroupSchemeFixedR8.skewEnd D.G (1 : Aut D.G) D.psi (wordLength + 1) :=
    HomogeneousQuotientSkewWordR8.groupMap_eq_skew
      k wordLength D.G (Iso.refl D.G) D.psi
  let reeEta := (fixedPoints k F).subtype

  -- The original field actor and the selected positive scheme power are fixed
  -- before this application, with the SAME phi, chi and rational conjugator h.
  have hReeGeneratorPoint (x : fixedPoints k F) :
      reeEta x ≫ D.psi.hom.hom = reeEta (reePsi x) := by
    change pointEnd k D.psi x.val =
      ((phi ^ (orderOf phi /
        Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi))) x).val
    rw [hSelectedScheme]
    have hp := FiniteModelFixedPowerR12.fixedAut_pow_val F0 k D.G
      sigmaBase F hSigmaCommute hSigmaDomain
      (orderOf phi / Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi)) x
    rw [← hPhi] at hp
    exact hp.symm

  -- This is the original corrected Levi square transported by the SAME h.
  -- It supplies hrestrict in the existing B0/B1 product construction.

  have hReeQuotientOrder :
      orderOf (QuotientGroup.mk' reeKernel reeC0) = wordLength + 1 := by
    have hq := (QuotientGroup.quotientBot : reeC ⧸ reeKernel ≃* reeC).orderOf_eq
      (QuotientGroup.mk' reeKernel reeC0)
    change orderOf reeC0 = orderOf (QuotientGroup.mk' reeKernel reeC0) at hq
    have hc : orderOf reeC0 = orderOf reePsi :=
      (orderOf_injective reeC.subtype Subtype.val_injective reeC0).symm
    have hs : orderOf reePsi =
        Nat.card (CyclicCharacterStabilizerR12.stabilizer phi chi) :=
      (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.1
    exact hq.symm.trans (hc.trans (hs.trans hWordLength.symm))

  have hReeQuotientGenerates :
      Subgroup.zpowers (QuotientGroup.mk' reeKernel reeC0) = ⊤ := by
    apply (Subgroup.eq_top_iff' _).mpr
    intro x
    let e : reeC ⧸ reeKernel ≃* reeC := QuotientGroup.quotientBot
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (e x).property
    refine Subgroup.mem_zpowers_iff.mpr ⟨z, e.injective ?_⟩
    rw [map_zpow]
    change reeC0 ^ z = e x
    exact Subtype.ext hz

  have hReeKernelPoint (a : reeKernel) (x : fixedPoints k F) :
      reeEta x ≫ (reeKernelAction a).hom.hom.hom = reeEta (reeC.subtype a x) := by
    have ha : (a : reeC) = 1 := a.property
    change reeEta x ≫ 𝟙 D.G.X = reeEta (reeC.subtype a.val x)
    rw [ha, map_one, MulAut.one_apply, Category.comp_id]

  have hReeKernelCommutes (a : reeKernel) :
      (reeKernelAction a).hom ≫ D.psi =
        D.psi ≫ (reeKernelAction (Feit.conjugationAction
          reeKernel reeC0 a)).hom := by
    change (𝟙 D.G) ≫ D.psi = D.psi ≫ 𝟙 D.G
    exact (Category.id_comp D.psi).trans (Category.comp_id D.psi).symm

  let reeActor := CategoricalSkewAmbientActionR8.ambientAction D.G
    reeKernel reeC0 reeKernelAction wordLength hReeQuotientOrder hReeQuotientGenerates
  let reeTuple := HomogeneousSkewOriginalPointCovarianceR8.tuple
    k wordLength D.G D.psi reeEta

  have hReeTupleCovariance (a : reeC) (x : fixedPoints k F) :
      reeTuple x ≫ (reeActor a).hom.hom.hom = reeTuple (reeC.subtype a x) :=
    HomogeneousSkewOriginalPointCovarianceR8.covariance k wordLength D.G D.psi
      reeEta reeC.subtype reeKernel reeC0 reeKernelAction
      hReeQuotientOrder hReeQuotientGenerates hReeKernelPoint hReeGeneratorPoint a x

  have hReeTupleFixed (x : fixedPoints k F) :
      reeTuple x ≫ reePhi.hom.hom = reeTuple x := by
    rw [hReePhi]
    have hp : D.psi ^ (wordLength + 1) =
        F ≫ (reeKernelAction (CyclicQuotientActionExtension.powerElement
          reeKernel reeC0)).hom := by
      change D.psi ^ (wordLength + 1) = F ≫ 𝟙 D.G
      exact hpower.trans (Category.comp_id F).symm
    exact HomogeneousSkewOriginalSemidirectR8.tuple_fixed k reeKernel reeC0
      reeKernelAction wordLength D.psi reeEta F (fun x => x.property) hp x

  have hReeActorCommutes (a : reeC) :
      (reeActor a).hom ≫ reePhi = reePhi ≫ (reeActor a).hom := by
    rw [hReePhi]
    exact CategoricalSkewAmbientCommutationR8.ambient_commutes D.G
      reeKernel reeC0 reeKernelAction wordLength hReeQuotientOrder
      hReeQuotientGenerates D.psi hReeKernelCommutes a

  have hReeActorNormalizes (a : reeC) :
      reeActor a ∈ SchemeAutomorphismNormalizerR8.normalizer reeInc :=
    CategoricalSkewRadicalActionR8.ambient_normalizes D.i reeKernel reeC0
      reeKernelAction (fun _ => (1 : Aut D.U))
      (fun _ => by
        change D.i ≫ 𝟙 D.G = (𝟙 D.U) ≫ D.i
        exact (Category.comp_id D.i).trans (Category.id_comp D.i).symm)
      wordLength hReeQuotientOrder hReeQuotientGenerates a

  -- Stability of the actual finite Levi is already the SAME hL in Raw.
  have hReeLowerNormalizes (l : reeL) :
      GroupSchemeImageNormalizerR8.innerHom k reePG (reeTuple l.val) ∈
        SchemeAutomorphismNormalizerR8.normalizer reeInc :=
    ree_lower_tuple_normalizes D F hQuotient E i hF h hf hLevi
      reePsi hL wordLength hReeGeneratorPoint l

  let reeAmbient := TrialityOriginalPrimaryAmbientR51.ambientAction
    k reePG reeC.subtype reeTuple reeActor hReeTupleCovariance
  let reeLowerAmbient := reeAmbient.comp reeH.subtype

  have hReeLowerAmbientNormalizes (b : reeH) :
      reeLowerAmbient b ∈ SchemeAutomorphismNormalizerR8.normalizer reeInc := by
    have hlow : CyclicLiftGeometryR14.lower reePsi reeL ≤
        (SchemeAutomorphismNormalizerR8.normalizer reeInc).comap reeAmbient := by
      rintro x ⟨l, hl, rfl⟩
      change GroupSchemeImageNormalizerR8.innerHom k reePG (reeTuple l) *
        reeActor 1 ∈ SchemeAutomorphismNormalizerR8.normalizer reeInc
      rw [map_one, mul_one]
      exact hReeLowerNormalizes ⟨l, hl⟩
    have hgen : CyclicLiftGeometryR14.lift reePsi 1 ∈
        (SchemeAutomorphismNormalizerR8.normalizer reeInc).comap reeAmbient := by
      change GroupSchemeImageNormalizerR8.innerHom k reePG (reeTuple 1) *
        reeActor reeC0 ∈ SchemeAutomorphismNormalizerR8.normalizer reeInc
      rw [map_one, map_one, one_mul]
      exact hReeActorNormalizes reeC0
    have hcar : reeH ≤
        (SchemeAutomorphismNormalizerR8.normalizer reeInc).comap reeAmbient :=
      sup_le hlow (Subgroup.zpowers_le.mpr hgen)
    exact hcar b.property

  let reePoints := reeTuple.comp (CyclicAutomorphismAmbient.normalEquiv reePsi).symm.toMonoidHom
  have hReeCovariance (b : reeH) (n : reeN) :
      reePoints n ≫ (reeLowerAmbient b).hom.hom.hom =
        reePoints (SkewLeviFiberProduct.action reeN reeH b n) := by
    change reeTuple n.val.left ≫ (reeAmbient b.val).hom.hom.hom =
      reeTuple ((b.val * n.val * b.val⁻¹).left)
    have hn : n.val = SemidirectProduct.inl n.val.left :=
      SemidirectProduct.ext rfl n.property
    exact (TrialityOriginalPrimaryAmbientR51.ambient_conjugation
      k reePG reeC.subtype reeTuple reeActor hReeTupleCovariance b.val n.val.left).trans
        (congrArg (fun v : CyclicAutomorphismAmbient.Ambient reePsi =>
          reeTuple ((b.val * v * b.val⁻¹).left)) hn.symm)

  have hReePointsFixed (n : reeN) :
      reePoints n ≫ reePhi.hom.hom = reePoints n :=
    hReeTupleFixed n.val.left
  have hReeAmbientCommutes (b : reeH) :
      (reeLowerAmbient b).hom ≫ reePhi = reePhi ≫ (reeLowerAmbient b).hom :=
    TrialityOriginalPrimaryAmbientR51.ambient_commutes k reePG reeC.subtype
      reeTuple reeActor hReeTupleCovariance reePhi hReeTupleFixed hReeActorCommutes b.val
  have hReeInner (n : (reeN ⊓ reeH : Subgroup (CyclicAutomorphismAmbient.Ambient reePsi))) :
      (reeLowerAmbient (Subgroup.inclusion inf_le_right n)).hom.hom.hom =
        SchemeGroupTranslationsR8.translate k reePG
          (reePoints (Subgroup.inclusion inf_le_left n))
          (reePoints (Subgroup.inclusion inf_le_left n)) :=
    TrialityOriginalPrimaryAmbientR51.ambient_inner k reePG reeC.subtype
      reeTuple reeActor hReeTupleCovariance n.val n.property.1

  let reeRadical (b : reeH) := Classical.choose (hReeLowerAmbientNormalizes b)
  have hReeRadicalSquare (b : reeH) :
      reeInc ≫ (reeLowerAmbient b).hom = (reeRadical b).hom ≫ reeInc :=
    Classical.choose_spec (hReeLowerAmbientNormalizes b)
  have hReePft : LocallyOfFiniteType reePG.X.hom := hProdReductive.1.1
  have hReePqc : QuasiCompact reePG.X.hom := hProdReductive.1.2.1
  have hReePaff : IsAffine reePG.X.left := hProdReductive.1.2.2.1
  have hReePred : IsReduced reePG.X.left := hProdReductive.1.2.2.2.1
  letI : LocallyOfFiniteType reePG.X.hom := hReePft
  letI : QuasiCompact reePG.X.hom := hReePqc
  letI : IsAffine reePG.X.left := hReePaff
  letI : IsClosedImmersion jconst.hom.hom.left := hjconst
  have hReePUft : LocallyOfFiniteType reePU.X.hom :=
    GroupSchemeFiniteProductGeometryR8.locallyOfFiniteType
      k (Fin (wordLength + 1)) (fun _ => D.U) (fun _ => E.radical.2.1.1)
  have hReePUqc : QuasiCompact reePU.X.hom :=
    GroupSchemeFiniteProductGeometryR8.quasiCompact
      k (Fin (wordLength + 1)) (fun _ => D.U) (fun _ => E.radical.2.1.2.1)
  have hReeIncClosed : IsClosedImmersion reeInc.hom.hom.left :=
    GroupSchemeFiniteProductGeometryR8.inclusion_isClosedImmersion
      k (Fin (wordLength + 1)) (fun _ => D.G) (fun _ => D.U)
      (fun _ => D.i) (fun _ => D.hi)
  have hReeVft : LocallyOfFiniteType Vconst.X.hom := by
    rw [← jconst.hom.hom.w]
    infer_instance
  have hReeVqc : QuasiCompact Vconst.X.hom := by
    rw [← jconst.hom.hom.w]
    infer_instance

  let Qconst := Classical.choice (hQuotient reePG reePU reeInc
    hReePft hReePqc hReePaff hReePUft hReePUqc hReeIncClosed)
  let Rconst := Classical.choice (hQuotient reePG Vconst jconst
    hReePft hReePqc hReePaff hReeVft hReeVqc hjconst)
  let Wconst := HomogeneousQuotientOrbitR8.intersectionQuotient
    k reeInc jconst hReeIncClosed hjconst hReePft hReePqc hReePaff hQuotient
  let orbitconst := HomogeneousQuotientIntersectionMapR8.orbit
    k reeInc jconst Qconst Rconst Wconst
  have hOrbitConst : Wconst.quotientMap ≫ orbitconst =
      Limits.prod.lift Qconst.quotientMap Rconst.quotientMap :=
    HomogeneousQuotientIntersectionMapR8.orbit_square
      k reeInc jconst Qconst Rconst Wconst
  let stepconst := qImage
  have hStepConst : reeInc ≫ reePhi = stepconst ≫ jconst := by
    rw [hReePhi]
    exact hImageSquare.symm
  have hConstImage : (reeInc ≫ reePhi).hom.hom.left.ker = jconst.hom.hom.left.ker := by
    rw [hStepConst]
    exact AffineSchemeInjectiveImageR8.ker_comp_of_appTop_injective
      stepconst.hom.hom.left jconst.hom.hom.left hImageInjective

  let reeCanonicalFactor := HomogeneousQuotientOrbitR8.canonicalFactor
    k reeInc jconst hReeIncClosed hjconst hReePft hReePqc hReePaff
    hQuotient Qconst Rconst hReePred hOrbit
  have hReeCanonicalOrbit := HomogeneousQuotientIntersectionMapR8.canonicalOrbit_eq
    k reeInc jconst Qconst Rconst hReeIncClosed hjconst hReePft hReePqc hReePaff hQuotient
  have hReeOrbitFactor : LocallyClosedSchemeFactorR8.Factorization orbitconst.left := by
    have hleft :
        (HomogeneousQuotientOrbitR8.canonicalOrbit k reeInc jconst
          hReeIncClosed hjconst hReePft hReePqc hReePaff hQuotient Qconst Rconst).left =
          orbitconst.left :=
      congrArg (fun f : Wconst.quotient ⟶ Qconst.quotient ⨯ Rconst.quotient => f.left)
        hReeCanonicalOrbit
    exact hleft ▸ reeCanonicalFactor
  have hConstFinite : LocallyOfFiniteType
      (HomogeneousLangFiberR8.locus k Qconst Rconst reePhi stepconst hStepConst orbitconst).hom :=
    HomogeneousLangFiniteTypeR8.locus_locallyOfFiniteType
      k Qconst Rconst reePhi stepconst hStepConst orbitconst Wconst.quotient_locallyOfFiniteType
  have hConstQC : QuasiCompact
      (HomogeneousLangFiberR8.locus k Qconst Rconst reePhi stepconst hStepConst orbitconst).hom :=
    HomogeneousLangFiniteTypeR8.locus_quasiCompact
      k Qconst Rconst reePhi stepconst hStepConst orbitconst Wconst.quotient_quasiCompact
  have hConstDiagonal : IsClosedImmersion (Limits.pullback.diagonal
      (HomogeneousLangFiberR8.locus k Qconst Rconst reePhi stepconst hStepConst orbitconst).hom) :=
    HomogeneousLangFiniteTypeR8.locus_closedDiagonal
      k Qconst Rconst reePhi stepconst hStepConst orbitconst hReeOrbitFactor

  letI : IsClosedImmersion jconst.hom.hom.left := hjconst
  let reeImage := HomogeneousLangImageActionR8.targetRestriction k reeInc
    jconst reePhi hConstImage reeLowerAmbient reeRadical hReeRadicalSquare hReeAmbientCommutes

  let reeScheme : TrialityOriginalPrimarySchemeSourceR50.SchemeData k reeN reeH := {
    G := reePG
    U := reePU
    V := Vconst
    i := reeInc
    j := jconst
    Q := Qconst
    R := Rconst
    W := Wconst
    orbit := orbitconst
    orbit_square := hOrbitConst
    F := reePhi
    step := stepconst
    step_square := hStepConst
    finiteType := hConstFinite
    quasiCompact := hConstQC
    closedDiagonal := hConstDiagonal
    point := reePoints
    ambient := reeLowerAmbient
    radical := reeRadical
    image := reeImage
    radical_square := hReeRadicalSquare
    image_square := HomogeneousLangImageActionR8.target_square k reeInc
      jconst reePhi hConstImage reeLowerAmbient reeRadical hReeRadicalSquare hReeAmbientCommutes
    covariance := hReeCovariance
    fixed_point := hReePointsFixed
    commutes := hReeAmbientCommutes
    inner := hReeInner }
  let reeX := TrialityOriginalPrimarySchemeSourceR50.geometry reeN reeH reeScheme
  let reeAction := TrialityOriginalPrimarySchemeSourceR50.fibreAction reeN reeH reeScheme
  have hReeNormalTrace (x : reeN × reeN.subgroupOf reeH) :
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeX ell reeAction
        (VirtualDiagonalCentralizer.normalProductInclusion reeN reeH x) =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeX ell
        (TrialityOriginalPrimarySchemeSourceR50.normalAction reeN reeH reeScheme) x :=
    TrialityOriginalPrimarySchemeSourceR50.original_normal_trace
      reeN reeH reeScheme C ell x

  let reeIntersection := CoprimeMultiplicitySourceGeometryR2.intersectionEquiv reeN reeH
  let reeBPoint := TrialityOriginalNormalTranslationR50.lowerPoint reeN reeH reeScheme
  let reeNormalRadical (m : reeN.subgroupOf reeH) :=
    reeRadical (HomogeneousLangFiberProductActionR8.normalToB reeN reeH (reeIntersection m))
  let reeNormalImage (m : reeN.subgroupOf reeH) :=
    reeImage (HomogeneousLangFiberProductActionR8.normalToB reeN reeH (reeIntersection m))

  have hReeNormalRadical (m : reeN.subgroupOf reeH) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := reeInc) (reeBPoint m) (reeNormalRadical m).hom :=
    HomogeneousLangFiberProductActionR8.normalizes_of_inner k
      reePoints reeLowerAmbient reeRadical hReeRadicalSquare
      (HomogeneousLangFiberProductActionR8.normalToN reeN reeH (reeIntersection m))
      (HomogeneousLangFiberProductActionR8.normalToB reeN reeH (reeIntersection m))
      (hReeInner (reeIntersection m))

  have hReeNormalImage (m : reeN.subgroupOf reeH) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := jconst) (reeBPoint m) (reeNormalImage m).hom :=
    HomogeneousLangFiberProductActionR8.normalizes_of_inner k
      reePoints reeLowerAmbient reeImage
      (HomogeneousLangImageActionR8.target_square k reeInc
        jconst reePhi hConstImage reeLowerAmbient reeRadical
        hReeRadicalSquare hReeAmbientCommutes)
      (HomogeneousLangFiberProductActionR8.normalToN reeN reeH (reeIntersection m))
      (HomogeneousLangFiberProductActionR8.normalToB reeN reeH (reeIntersection m))
      (hReeInner (reeIntersection m))

  have hReeBPointFixed (m : reeN.subgroupOf reeH) :
      reeBPoint m ≫ reePhi.hom.hom = reeBPoint m :=
    TrialityOriginalNormalTranslationR50.lowerPoint_fixed reeN reeH reeScheme m

  have hReeNormalTraceFunction :
      (fun x : reeN × reeN.subgroupOf reeH =>
        ClassicalCompactSupportInterfaceR8.eulerTrace C reeX ell reeAction
          (VirtualDiagonalCentralizer.normalProductInclusion reeN reeH x)) =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeX ell
        (TrialityOriginalNormalTranslationR50.translationAction
          reeN reeH reeScheme reeNormalRadical reeNormalImage
          hReeNormalRadical hReeNormalImage) := by
    funext x
    exact (hReeNormalTrace x).trans
      (TrialityOriginalNormalTranslationR50.original_normal_translation_trace
        reeN reeH reeScheme reeNormalRadical reeNormalImage
        hReeNormalRadical hReeNormalImage C ell x)

  -- n is literally the constant zero image in Aconst, so iOriginal is reeInc.
  -- Qconst/Rconst/Wconst/IntersectionMap.orbit are the same constructed objects.
  -- The published compact-support source C/ell and both finite groups are fixed.
  have hReeProductTrace := EvenDOriginalProductTraceR58.euler_trace
    Aconst jconst Qconst Rconst Wconst reePhi stepconst hStepConst
    hConstFinite hConstQC hConstDiagonal
    reePoints reeBPoint reeNormalRadical reeNormalImage
    hReeNormalRadical hReeNormalImage hReePointsFixed hReeBPointFixed
    Nat.prime_two C hSupport hIso ell

  -- The result's model trace is inferred from the exact public ProductTrace
  -- signature; no generated private declaration name is called or exported.
  have hReeToProductTrace := hReeNormalTraceFunction.trans hReeProductTrace.symm
  have hReeToProductContraction
      (theta : Irr (reeN.subgroupOf reeH)) (n : reeN) :=
    congrArg (fun tr : reeN × reeN.subgroupOf reeH → ℂ =>
      FiniteBimoduleContractionR8.contract tr
        (theta : reeN.subgroupOf reeH → ℂ) n) hReeToProductTrace

  -- Remaining: identify these actual product-point maps with the SAME fixed
  -- group coordinates used by B0, then apply the certified BDR comparison in its
  -- precise original dual/series domain. This fragment proves no hRadical yet.

  -- Cancel the public forward lower equivalence with its inverse. The plain
  -- left projection is used only by congrArg, never as a bundled group map.
  have hReeLowerValue (m : reeN.subgroupOf reeH) :
      (reeRangeLower m).val = m.val.val.left := by
    have hforward :
        (CyclicLiftGeometryR14.lowerEquiv reePsi reeL
          (ReeG4OriginalRawOrdinaryR58.lowerCoordinates reePsi reeL hL m) :
            CyclicAutomorphismAmbient.Ambient reePsi) = m.val.val := by
      unfold ReeG4OriginalRawOrdinaryR58.lowerCoordinates
      simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply,
        MulEquiv.subgroupCongr_apply,
        CoprimeMultiplicitySourceGeometryR2.intersectionEquiv_coe]
    have hvalue :
        (SemidirectProduct.inl ((reeRangeLower m).val) :
          CyclicAutomorphismAmbient.Ambient reePsi) = m.val.val :=
      (CyclicLiftGeometryR14.lowerEquiv_val reePsi reeL (reeRangeLower m)).symm.trans hforward
    simpa only [SemidirectProduct.left_inl] using
      congrArg (fun x : CyclicAutomorphismAmbient.Ambient reePsi => x.left) hvalue

  -- Reuse the public product-Levi factor consequence on the SAME Aconst.
  have hReeProductLevi : reeB0.iM ≫ reeB0.iP =
      SkewEndomorphismNaturalityR8.productMap (E.iM ≫ E.iP) (wordLength + 1) :=
    EvenDOriginalProductQuotientsR58.product_levi_factor Aconst

  have hReeUpperPoint (n : reeN) :
      (reeUpperCoordinates n).val = reePoints n := by
    rfl

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 10_BEFORE_LOWER_POINT"
      (← IO.getStderr).flush
  have hReeLowerPoint (m : reeN.subgroupOf reeH) :
      EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0
        (reeLowerCoordinates m) = reeBPoint m := by
    change (reeLowerCoordinates m).val ≫ (reeB0.iM ≫ reeB0.iP).hom.hom = reeBPoint m
    refine (congrArg (fun f : reeB0.M ⟶ reeB0.G =>
      (reeLowerCoordinates m).val ≫ f.hom.hom) hReeProductLevi).trans ?_
    apply SourceLeviSkewPointNaturalityR10.inclusion_of_value
      k E.M D.G (E.iM ≫ E.iP) psiL D.psi hReeLeviSquare.symm wordLength
      (reeLowerCoordinates m).val (reeOriginalLower (reeRangeLower m)).val
      m.val.val.left.val (reeBPoint m)
    · rfl
    · exact (ReeOriginalNormalizedOrdinaryR58.original_lower_point
        D F hQuotient E i hF h hf hLevi (reeRangeLower m)).trans
          (congrArg (fun x : fixedPoints k F => x.val) (hReeLowerValue m))
    · rfl

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 20_AFTER_LOWER_POINT"
      (← IO.getStderr).flush
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 21_AFTER_UPPER_POINT_MAP"
      (← IO.getStderr).flush


  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22_AFTER_LOWER_POINT_MAP"
      (← IO.getStderr).flush
  let reeQ0 := EvenDOriginalProductQuotientsR58.radicalQuotient Aconst Qconst
  let reeR0 := Rconst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22A_AFTER_Q_R"
      (← IO.getStderr).flush
  let reeP0 := EvenDOriginalProductQuotientsR58.intersectionQuotient Aconst jconst Wconst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22B_AFTER_P"
      (← IO.getStderr).flush
  let reeO0 := HomogeneousQuotientIntersectionMapR8.orbit
    k (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
        Aconst.P
        (fun _ => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J
          (EvenDTrialityVaryingImagesR55.image D 0)) Aconst.iU ≫
      HomogeneousQuotientFiniteProductR8.inclusion k (Fin (wordLength + 1))
        (fun _ => D.G) Aconst.P Aconst.iP)
    jconst reeQ0 reeR0 reeP0
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C_AFTER_ORBIT"
      (← IO.getStderr).flush
  have hReeRegular0Model := EvenDOriginalProductRegularityR58.regularity
    (k := k) (D := D) (J := Fin (wordLength + 1))
    (n := fun _ : Fin (wordLength + 1) => 0)
    (M := E.M) (ell := E.iM ≫ E.iP) (V := Vconst)
    Aconst jconst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C0A_AFTER_REGULARITY_MODEL"
      (← IO.getStderr).flush
  have hReeRegular0Quotients := hReeRegular0Model Qconst Rconst Wconst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C0B_AFTER_REGULARITY_QUOTIENTS"
      (← IO.getStderr).flush
  have hReeRegular0Base := hReeRegular0Quotients reePhi stepconst hStepConst
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C1_AFTER_REGULARITY_BASE"
      (← IO.getStderr).flush
  have hReeRegular0Finite := hReeRegular0Base hConstFinite
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C2_AFTER_REGULARITY_FINITE"
      (← IO.getStderr).flush
  have hReeRegular0QC := hReeRegular0Finite hConstQC
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22C3_AFTER_REGULARITY_QC"
      (← IO.getStderr).flush
  have hReeRegular0 := hReeRegular0QC hConstDiagonal
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 22D_AFTER_REGULARITY"
      (← IO.getStderr).flush
  let reeModelGeometry0 := EvenDOriginalBDRNormalTraceR57.modelGeometry
    reeB0 reeQ0 reeR0 reeP0 hReeRegular0.1 hReeRegular0.2.1 hReeRegular0.2.2

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 23_AFTER_REGULARITY_GEOMETRY"
      (← IO.getStderr).flush
  have hReeModelRadical (m : reeN.subgroupOf reeH) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := reeB0.iU ≫ reeB0.iP) (reeBPoint m) (reeNormalRadical m).hom := by
    have hfactor : reeB0.iU ≫ reeB0.iP = reeInc :=
      EvenDOriginalProductQuotientsR58.product_radical_factor Aconst
    exact Eq.mpr (congrArg
      (fun i0 : reeB0.U ⟶ reeB0.G =>
        HomogeneousQuotientTranslationsR8.Normalizes k
          (i := i0) (reeBPoint m) (reeNormalRadical m).hom) hfactor)
      (hReeNormalRadical m)

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 24_AFTER_MODEL_RADICAL"
      (← IO.getStderr).flush
  let reeCU0 (m : fixedPoints k reeB0.sigmaM) :=
    reeNormalRadical (reeLowerCoordinates.symm m)
  let reeCJ0 (m : fixedPoints k reeB0.sigmaM) :=
    reeNormalImage (reeLowerCoordinates.symm m)
  have hReeCU0 (m : fixedPoints k reeB0.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := reeB0.iU ≫ reeB0.iP)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0 m) (reeCU0 m).hom := by
    exact ree_normalizes_of_equiv_point (reeB0.iU ≫ reeB0.iP) reeLowerCoordinates
      reeBPoint (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0)
      reeNormalRadical hReeLowerPoint hReeModelRadical m
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 25_AFTER_INVERSE_RADICAL"
      (← IO.getStderr).flush
  have hReeCJ0 (m : fixedPoints k reeB0.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := reeB0.j)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0 m) (reeCJ0 m).hom := by
    exact ree_normalizes_of_equiv_point (reeB0.j) reeLowerCoordinates
      reeBPoint (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0)
      reeNormalImage hReeLowerPoint hReeNormalImage m

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 26_AFTER_INVERSE_IMAGE"
      (← IO.getStderr).flush
  let reeProductAction0 := HomogeneousLangTranslationActionR8.action
    k (reeB0.iU ≫ reeB0.iP) reeB0.j reeQ0 reeR0 reeP0 reeO0
    (HomogeneousQuotientIntersectionMapR8.orbit_square
      k (reeB0.iU ≫ reeB0.iP) reeB0.j reeQ0 reeR0 reeP0)
    reeB0.sigma reeB0.step reeB0.imageFactorization.symm
    reePoints reeBPoint reeNormalRadical reeNormalImage
    hReeModelRadical hReeNormalImage hReePointsFixed hReeBPointFixed
  let reeModelAction0 := EvenDOriginalBDRNormalTraceR57.modelAction
    reeB0 reeQ0 reeR0 reeP0 reeCU0 reeCJ0 hReeCU0 hReeCJ0

  have hReeAction0 (n : reeN) (m : reeN.subgroupOf reeH) :
      reeProductAction0 (n,m) =
        reeModelAction0 (reeUpperCoordinates n, reeLowerCoordinates m) :=
    ree_translation_action_at k (reeB0.iU ≫ reeB0.iP) reeB0.j
      reeQ0 reeR0 reeP0 reeO0
      (HomogeneousQuotientIntersectionMapR8.orbit_square
        k (reeB0.iU ≫ reeB0.iP) reeB0.j reeQ0 reeR0 reeP0)
      reeB0.sigma reeB0.step reeB0.imageFactorization.symm
      reePoints reeBPoint reeNormalRadical reeNormalImage
      hReeModelRadical hReeNormalImage hReePointsFixed hReeBPointFixed
      (GroupSchemeFixedPointActionR8.inclusion k reeB0.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB0)
      reeCU0 reeCJ0 hReeCU0 hReeCJ0
      (GroupSchemeFixedPointActionR8.inclusion_fixed k reeB0.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint_fixed reeB0)
      n m (reeUpperCoordinates n) (reeLowerCoordinates m)
      (hReeUpperPoint n).symm (hReeLowerPoint m).symm

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 27_AFTER_ACTION_IDENTITY"
      (← IO.getStderr).flush
  let reeNormalTrace : reeN × reeN.subgroupOf reeH → ℂ := fun x =>
    ClassicalCompactSupportInterfaceR8.eulerTrace C reeX ell reeAction
      (VirtualDiagonalCentralizer.normalProductInclusion reeN reeH x)
  have hReeNormalToModel : reeNormalTrace =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry0 ell reeProductAction0 :=
    hReeToProductTrace

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 28_AFTER_NORMAL_TRACE"
      (← IO.getStderr).flush
  have hReeTrace0 (n : reeN) (m : reeN.subgroupOf reeH) :
      reeNormalTrace (n,m) =
        ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry0 ell
          reeModelAction0 (reeUpperCoordinates n, reeLowerCoordinates m) := by
    refine (congrFun hReeNormalToModel (n,m)).trans ?_
    unfold ClassicalCompactSupportInterfaceR8.eulerTrace
      ClassicalCompactSupportInterfaceR8.representation
    apply Finset.sum_congr rfl
    intro degree hdegree
    refine congrArg (fun z : ℂ => (-1 : ℂ)^degree * z) ?_
    change (C.automorphismRepresentation reeModelGeometry0 ell degree).character
        (reeProductAction0 (n,m)) =
      (C.automorphismRepresentation reeModelGeometry0 ell degree).character
        (reeModelAction0 (reeUpperCoordinates n, reeLowerCoordinates m))
    exact congrArg (C.automorphismRepresentation reeModelGeometry0 ell degree).character
      (hReeAction0 n m)

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 29_AFTER_TRACE_IDENTITY"
      (← IO.getStderr).flush
  have hReeConstantModelContraction
      (theta : Irr (reeN.subgroupOf reeH)) (n : reeN) :
      FiniteBimoduleContractionR8.contract reeNormalTrace (theta : _ → ℂ) n =
        FiniteBimoduleContractionR8.contract
          (ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry0 ell reeModelAction0)
          (VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta : _ → ℂ)
          (reeUpperCoordinates n) := by
    let beta0 := VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta
    have hb : (theta : reeN.subgroupOf reeH → ℂ) =
        fun m => beta0 (reeLowerCoordinates m) := by
      funext m
      simp only [beta0, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
    refine (congrArg (fun b : reeN.subgroupOf reeH → ℂ =>
      FiniteBimoduleContractionR8.contract reeNormalTrace b n) hb).trans ?_
    exact FiniteBimoduleContractionEquivalenceR8.of_trace_equiv
      reeUpperCoordinates reeLowerCoordinates reeNormalTrace
      (ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry0 ell reeModelAction0)
      hReeTrace0 (beta0 : fixedPoints k reeB0.sigmaM → ℂ) n

  -- Next use the SAME reeB0/reeQ0/reeR0/reeP0/reeCU0/reeCJ0 in the certified
  -- BDR application and the SAME beta0; no extra trace compatibility is input.

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 30_AFTER_CONSTANT_CONTRACTION"
      (← IO.getStderr).flush
  let reeV := ReeOriginalRadicalOrdinaryR58.originalVarying
    D F hQuotient E i hF h hf wordLength hpower hProduct
  let reeJs := HomogeneousQuotientSkewWordR8.targetGroup
    k reeV.r reeV.H reeV.J0
  let reeJsInclusion := HomogeneousQuotientSkewWordR8.targetInclusion
    k reeV.r reeV.G reeV.H reeV.J0 reeV.i reeV.j0
  let reeJ1 := HomogeneousQuotientFiniteProductR8.inclusion k (Fin (reeV.r+1))
    (fun _ => reeV.G) reeJs reeJsInclusion
  let reeF1 := HomogeneousQuotientProductNaturalityR8.groupMap
    k (Fin (reeV.r+1)) (fun _ => reeV.G) (fun _ => reeV.G)
    (HomogeneousQuotientSkewWordR8.predecessor reeV.r)
    (HomogeneousQuotientSkewWordR8.ambientStep k reeV.r reeV.G reeV.sigma reeV.psi)
  let reeStep1 := HomogeneousQuotientProductNaturalityR8.groupMap
    k (Fin (reeV.r+1)) reeV.H reeJs
    (HomogeneousQuotientSkewWordR8.predecessor reeV.r)
    (HomogeneousQuotientSkewWordR8.subgroupStep
      k reeV.r reeV.H reeV.J0 reeV.s0 reeV.ss)
  have hReeStep1 := HomogeneousQuotientProductNaturalityR8.inclusion_square
    k (Fin (reeV.r+1)) (fun _ => reeV.G) reeV.H (fun _ => reeV.G) reeJs
    reeV.i reeJsInclusion (HomogeneousQuotientSkewWordR8.predecessor reeV.r)
    (HomogeneousQuotientSkewWordR8.ambientStep k reeV.r reeV.G reeV.sigma reeV.psi)
    (HomogeneousQuotientSkewWordR8.subgroupStep
      k reeV.r reeV.H reeV.J0 reeV.s0 reeV.ss)
    (HomogeneousQuotientSkewWordR8.step_square k reeV.r reeV.G reeV.H
      reeV.J0 reeV.i reeV.j0 reeV.sigma reeV.psi reeV.s0 reeV.ss reeV.h0 reeV.hs)

  let reeA1 := (HomogeneousSkewLangTranslationR8.pointTuple
    k reeV.r reeV.G reeV.psi).comp reeV.a
  let reeBPoint1 := (HomogeneousSkewLangTranslationR8.pointTuple
    k reeV.r reeV.G reeV.psi).comp reeV.b
  let reeS1 := HomogeneousLangProductTranslationDataR8.sourceRestriction
    k (Fin (reeV.r+1)) reeV.H reeV.cH
  let reeTargetComponent := HomogeneousSkewLangTranslationR8.targetRestriction
    k reeV.r reeV.H reeV.J0 reeV.cH reeV.c0
  let reeT1 := HomogeneousLangProductTranslationDataR8.targetRestriction
    k (Fin (reeV.r+1)) reeJs reeTargetComponent
  have hReeS1 := HomogeneousLangProductTranslationDataR8.source_normalizes
    k (Fin (reeV.r+1)) (fun _ => reeV.G) reeV.H reeV.i reeBPoint1 reeV.cH
    (HomogeneousSkewLangTranslationR8.component_normalizes
      k reeV.r reeV.G reeV.H reeV.i reeV.psi reeV.b reeV.cH reeV.hcH)
  have hReeT1 := HomogeneousLangProductTranslationDataR8.target_normalizes
    k (Fin (reeV.r+1)) (fun _ => reeV.G) reeJs reeJsInclusion
    reeBPoint1 reeTargetComponent
    (HomogeneousSkewLangTranslationR8.target_normalizes
      k reeV.r reeV.G reeV.H reeV.J0 reeV.i reeV.j0 reeV.psi
      reeV.b reeV.cH reeV.c0 reeV.hcH reeV.hc0)
  have hReeA1Fixed (n : fixedPoints k F) :
      reeA1 n ≫ reeF1.hom.hom = reeA1 n :=
    HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k reeV.r reeV.G reeV.psi reeV.sigma reeV.F reeV.hpower (reeV.a n) (reeV.ha n)
  have hReeB1Fixed (m : reeL) :
      reeBPoint1 m ≫ reeF1.hom.hom = reeBPoint1 m :=
    HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k reeV.r reeV.G reeV.psi reeV.sigma reeV.F reeV.hpower (reeV.b m) (reeV.hb m)

  let reeQ1 := EvenDOriginalProductQuotientsR58.radicalQuotient Avary reeV.QG
  let reeR1 := reeV.RG
  let reeP1 := EvenDOriginalProductQuotientsR58.intersectionQuotient Avary reeJ1 reeV.P
  let reeO1 := HomogeneousQuotientIntersectionMapR8.orbit
    k (reeB1.iU ≫ reeB1.iP) reeB1.j reeQ1 reeR1 reeP1
  have hReeRegular1 := EvenDOriginalProductRegularityR58.regularity
    Avary reeJ1 reeV.QG reeV.RG reeV.P reeF1 reeStep1 hReeStep1
    reeV.hXft reeV.hXqc reeV.hXd
  let reeModelGeometry1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
    reeB1 reeQ1 reeR1 reeP1 hReeRegular1.1 hReeRegular1.2.1 hReeRegular1.2.2

  let reeUpper1 : fixedPoints k F ≃* fixedPoints k reeB1.sigma :=
    HomogeneousSkewFixedPointsR8.fixedIso k wordLength D.G
      (Iso.refl D.G) D.psi F hReeUpperPower
  let reeLower1 : reeL ≃* fixedPoints k reeB1.sigmaM :=
    reeOriginalLower.trans (HomogeneousSkewFixedPointsR8.fixedIso
      k wordLength E.M (Iso.refl E.M) psiL E.sigmaM hReeLowerPowerScheme)
  have hReeUpper1Point (n : fixedPoints k F) : (reeUpper1 n).val = reeA1 n := by
    rfl
  have hReeLower1Point (m : reeL) :
      EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1 (reeLower1 m) = reeBPoint1 m := by
    change (reeLower1 m).val ≫ (reeB1.iM ≫ reeB1.iP).hom.hom = reeBPoint1 m
    rw [show reeB1.iM ≫ reeB1.iP =
      SkewEndomorphismNaturalityR8.productMap (E.iM ≫ E.iP) (wordLength+1) from
        EvenDOriginalProductQuotientsR58.product_levi_factor Avary]
    apply SourceLeviSkewPointNaturalityR10.inclusion_of_value
      k E.M D.G (E.iM ≫ E.iP) psiL D.psi hReeLeviSquare.symm wordLength
      (reeLower1 m).val (reeOriginalLower m).val (reeV.b m) (reeBPoint1 m)
    · rfl
    · rfl
    · rfl

  have hReeS1Model (m : reeL) :
      HomogeneousQuotientTranslationsR8.Normalizes k
        (i := reeB1.iU ≫ reeB1.iP) (reeBPoint1 m) (reeS1 m).hom := by
    have hfactor : reeB1.iU ≫ reeB1.iP =
        HomogeneousQuotientFiniteProductR8.inclusion k (Fin (reeV.r+1))
          (fun _ => reeV.G) reeV.H reeV.i :=
      EvenDOriginalProductQuotientsR58.product_radical_factor Avary
    exact Eq.mpr (congrArg
      (fun i1 : reeB1.U ⟶ reeB1.G =>
        HomogeneousQuotientTranslationsR8.Normalizes k
          (i := i1) (reeBPoint1 m) (reeS1 m).hom) hfactor)
      (hReeS1 m)
  let reeCU1 (m : fixedPoints k reeB1.sigmaM) := reeS1 (reeLower1.symm m)
  let reeCJ1 (m : fixedPoints k reeB1.sigmaM) := reeT1 (reeLower1.symm m)
  have hReeCU1 (m : fixedPoints k reeB1.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := reeB1.iU ≫ reeB1.iP)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1 m) (reeCU1 m).hom := by
    exact ree_normalizes_of_equiv_point (reeB1.iU ≫ reeB1.iP) reeLower1
      reeBPoint1 (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1)
      reeS1 hReeLower1Point hReeS1Model m
  have hReeCJ1 (m : fixedPoints k reeB1.sigmaM) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := reeB1.j)
        (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1 m) (reeCJ1 m).hom := by
    exact ree_normalizes_of_equiv_point (reeB1.j) reeLower1
      reeBPoint1 (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1)
      reeT1 hReeLower1Point hReeT1 m

  let reeProductAction1 := HomogeneousLangTranslationActionR8.action
    k (reeB1.iU ≫ reeB1.iP) reeB1.j reeQ1 reeR1 reeP1 reeO1
    (HomogeneousQuotientIntersectionMapR8.orbit_square
      k (reeB1.iU ≫ reeB1.iP) reeB1.j reeQ1 reeR1 reeP1)
    reeB1.sigma reeB1.step reeB1.imageFactorization.symm
    reeA1 reeBPoint1 reeS1 reeT1 hReeS1Model hReeT1 hReeA1Fixed hReeB1Fixed
  let reeModelAction1 := EvenDOriginalBDRNormalTraceR57.modelAction
    reeB1 reeQ1 reeR1 reeP1 reeCU1 reeCJ1 hReeCU1 hReeCJ1
  have hReeAction1 (n : fixedPoints k F) (m : reeL) :
      reeProductAction1 (n,m) = reeModelAction1 (reeUpper1 n, reeLower1 m) :=
    ree_translation_action_at k (reeB1.iU ≫ reeB1.iP) reeB1.j
      reeQ1 reeR1 reeP1 reeO1
      (HomogeneousQuotientIntersectionMapR8.orbit_square
        k (reeB1.iU ≫ reeB1.iP) reeB1.j reeQ1 reeR1 reeP1)
      reeB1.sigma reeB1.step reeB1.imageFactorization.symm
      reeA1 reeBPoint1 reeS1 reeT1 hReeS1Model hReeT1 hReeA1Fixed hReeB1Fixed
      (GroupSchemeFixedPointActionR8.inclusion k reeB1.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint reeB1)
      reeCU1 reeCJ1 hReeCU1 hReeCJ1
      (GroupSchemeFixedPointActionR8.inclusion_fixed k reeB1.sigma)
      (EvenDOriginalBDRNormalTraceR57.lowerPoint_fixed reeB1)
      n m (reeUpper1 n) (reeLower1 m)
      (hReeUpper1Point n).symm (hReeLower1Point m).symm

  have hReeVaryingProductTrace := EvenDOriginalProductTraceR58.euler_trace
    Avary reeJ1 reeV.QG reeV.RG reeV.P reeF1 reeStep1 hReeStep1
    reeV.hXft reeV.hXqc reeV.hXd
    reeA1 reeBPoint1 reeS1 reeT1 hReeS1 hReeT1 hReeA1Fixed hReeB1Fixed
    Nat.prime_two C hSupport hIso ell
  have hReeSourceToModel :
      ClassicalCompactSupportInterfaceR8.eulerTrace C
        (TrialityOriginalSkewSourceR50.comparisonData reeV).source ell
        (TrialityOriginalSkewSourceR50.comparisonData reeV).sourceAction =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry1 ell
        reeProductAction1 := hReeVaryingProductTrace.symm

  have hReeVaryingTrace (n : fixedPoints k F) (m : reeL) :
      ClassicalCompactSupportInterfaceR8.eulerTrace C
        (TrialityOriginalSkewSourceR50.comparisonData reeV).source ell
        (TrialityOriginalSkewSourceR50.comparisonData reeV).sourceAction (n,m) =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry1 ell
        reeModelAction1 (reeUpper1 n, reeLower1 m) := by
    refine (congrFun hReeSourceToModel (n,m)).trans ?_
    unfold ClassicalCompactSupportInterfaceR8.eulerTrace
      ClassicalCompactSupportInterfaceR8.representation
    apply Finset.sum_congr rfl
    intro degree hdegree
    refine congrArg (fun z : ℂ => (-1 : ℂ)^degree * z) ?_
    change (C.automorphismRepresentation reeModelGeometry1 ell degree).character
        (reeProductAction1 (n,m)) =
      (C.automorphismRepresentation reeModelGeometry1 ell degree).character
        (reeModelAction1 (reeUpper1 n, reeLower1 m))
    exact congrArg (C.automorphismRepresentation reeModelGeometry1 ell degree).character
      (hReeAction1 n m)

  -- CommonParabolics uses literal identity fixed-point maps on these models.
  -- These equalities retain the original Raw normal/lower coordinates.
  have hReeUpperCommon (n : reeN) :
      reePrimal.upperFixed.symm (reeUpperCoordinates n) =
        reeUpper1 ((CyclicAutomorphismAmbient.normalEquiv reePsi).symm n) := by
    rfl
  have hReeLowerCommon (m : reeN.subgroupOf reeH) :
      reePrimal.lowerFixed.symm (reeLowerCoordinates m) =
        reeLower1 (reeRangeLower m) := by
    rfl
  let reeSecondTrace : fixedPoints k reeB0.sigma × fixedPoints k reeB0.sigmaM → ℂ :=
    fun x => ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry1 ell
      reeModelAction1 (reePrimal.upperFixed.symm x.1, reePrimal.lowerFixed.symm x.2)
  let reeSourceTrace : reeN × reeN.subgroupOf reeH → ℂ := fun x =>
    ClassicalCompactSupportInterfaceR8.eulerTrace C
      (TrialityOriginalSkewSourceR50.comparisonData reeV).source ell
      (TrialityOriginalSkewSourceR50.comparisonData reeV).sourceAction
      ((CyclicAutomorphismAmbient.normalEquiv reePsi).symm x.1, reeRangeLower x.2)
  have hReeSourceReindex (n : reeN) (m : reeN.subgroupOf reeH) :
      reeSourceTrace (n,m) = reeSecondTrace (reeUpperCoordinates n, reeLowerCoordinates m) := by
    change reeSourceTrace (n,m) =
      ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry1 ell
        reeModelAction1
          (reePrimal.upperFixed.symm (reeUpperCoordinates n),
            reePrimal.lowerFixed.symm (reeLowerCoordinates m))
    have hpair :
        (reePrimal.upperFixed.symm (reeUpperCoordinates n),
          reePrimal.lowerFixed.symm (reeLowerCoordinates m)) =
        (reeUpper1 ((CyclicAutomorphismAmbient.normalEquiv reePsi).symm n),
          reeLower1 (reeRangeLower m)) :=
      congrArg₂ Prod.mk (hReeUpperCommon n) (hReeLowerCommon m)
    exact (hReeVaryingTrace ((CyclicAutomorphismAmbient.normalEquiv reePsi).symm n)
      (reeRangeLower m)).trans (congrArg
        (fun z : fixedPoints k reeB1.sigma × fixedPoints k reeB1.sigmaM =>
          ClassicalCompactSupportInterfaceR8.eulerTrace C reeModelGeometry1 ell
            reeModelAction1 z) hpair.symm)
  have hReeVaryingModelContraction
      (theta : Irr (reeN.subgroupOf reeH)) (n : reeN) :
      FiniteBimoduleContractionR8.contract reeSourceTrace (theta : _ → ℂ) n =
        FiniteBimoduleContractionR8.contract reeSecondTrace
          (VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta : _ → ℂ)
          (reeUpperCoordinates n) := by
    let beta0 := VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta
    have hb : (theta : reeN.subgroupOf reeH → ℂ) =
        fun m => beta0 (reeLowerCoordinates m) := by
      funext m
      simp only [beta0, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
    refine (congrArg (fun b : reeN.subgroupOf reeH → ℂ =>
      FiniteBimoduleContractionR8.contract reeSourceTrace b n) hb).trans ?_
    exact FiniteBimoduleContractionEquivalenceR8.of_trace_equiv
      reeUpperCoordinates reeLowerCoordinates reeSourceTrace reeSecondTrace
      hReeSourceReindex (beta0 : fixedPoints k reeB0.sigmaM → ℂ) n

  -- BDR now has the SAME two model traces and SAME beta0 on both sides.
  -- Its precise dual/source/series and dimension hypotheses remain explicit.

  -- The generic retained constructor is used at these exact actual points.
  -- wordLength+1 is the word period, not the original field exponent.
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 40_AFTER_VARYING_CONTRACTION"
      (← IO.getStderr).flush
  let reeParameterData := TrialityOriginalFullCentralizerR58.originalParameter
    B0star (wordLength + 1) (Nat.zero_lt_succ wordLength)
    LstarScheme psiLstar FLstar hDualPower
    reeDualLevi reeFD reeTD hReeTD_F eStar hStar reeT0 hReeT0Fixed
  let reeDualParameter := reeParameterData.val
  have hReeParameterCoordinates :
      GroupSchemeNormTransportR12.pointMap k eStar.hom reeDualParameter.val =
        TrialityOriginalDualCycleR51.dualTuple
          k wordLength LstarScheme (1 : Aut LstarScheme) psiLstar
          (reeTD.symm reeT0) := reeParameterData.property

  have hReeSemisimpleOrder :
      ∀ t ∈ ({sOriginal.val} : Set (base k ⟶ GstarScheme.X)), reeFD t = t →
        ∃ n : ℕ, 0 < n ∧ Nat.Coprime n 2 ∧ t ^ n = 1 := by
    intro t ht _
    have ht0 : t = sOriginal.val := Set.mem_singleton_iff.mp ht
    subst t
    exact hOriginalPrimeToTwo

  have hReeFullCentralizer :=
    TrialityOriginalFullCentralizerR58.original_parameter_full_centralizer
      B0star (wordLength + 1) (Nat.zero_lt_succ wordLength)
      LstarScheme psiLstar FLstar hDualPower
      reeDualLevi reeFD reeTD hReeTD_F eStar hStar
      GstarScheme iLstar psiGstar hRestrictStar hPsiGeometric
      reeDualAmbient hReeLeviCoordinates eStarG hStarInclusion
      2 Nat.prime_two ({sOriginal.val} : Set (base k ⟶ GstarScheme.X))
      hReeSemisimpleOrder reeT0 (Set.mem_singleton _) hReeT0Fixed
      reeDualLevi hOriginalCentralizer le_rfl hCentralizerCriterion

  -- These are the BDR hypotheses for the CONSTRUCTED product parameter.
  -- The original full centralizer is used by the retained point-factorization
  -- proof before the fixed-model criterion is applied to all test schemes.
  have hReePrimeToTwo : OriginalBDRDesignatedSourceR57.PrimeToPSemisimple
      2 reeDualParameter := hReeFullCentralizer.1
  have hReeFull : OriginalBDRDesignatedSourceR57.FullCentralizerInLevi
      B0star reeDualParameter := hReeFullCentralizer.2

  -- Literal zero-coordinate certificate for the same original parameter.
  have hReeZeroCoordinate :
      GroupSchemeNormTransportR12.pointMap k iLstar
        (GroupSchemeProductNormalizerR8.pointProjection k (Fin (wordLength+1))
          (fun _ => LstarScheme) 0
          (GroupSchemeNormTransportR12.pointMap k eStar.hom reeDualParameter.val)) =
        sOriginal.val := by
    rw [hReeParameterCoordinates,
      TrialityOriginalDualCycleR51.dual_tuple_projection]
    change reeStarPoint (pointEnd k (psiLstar ^ (wordLength+1))
      (reeTD.symm reeT0)) = sOriginal.val
    rw [hDualPower]
    exact (GroupSchemeNormTransportR12.point_intertwines
      k iLstar FLstar FStar hFstar (reeTD.symm reeT0)).trans
        ((congrArg (pointEnd k FStar)
          (MonoidHom.apply_ofInjective_symm hReeStarInjective reeT0)).trans
            sOriginal.property)


  -- Both maps are the existing factor-zero projections; no inverse positive
  -- scheme endomorphism is used. The SAME rho reversal fixes zero on both sides.
  have hReeSameFactor : reePiStar reeDualParameter = reeSFactor := by
    apply Subtype.ext
    change GroupSchemeProductNormalizerR8.pointProjection k (Fin (wordLength+1))
        (fun _ => LstarScheme) 0
        (GroupSchemeNormTransportR12.pointMap k eStar.hom reeDualParameter.val) =
      reeTD.symm reeT0
    apply hReeStarInjective
    exact hReeZeroCoordinate.trans hReeSPointValue.symm
  have hReeSameOriginal :
      FiniteModelFixedInclusionR12.fixedMap k iLstar FLstar FStar hFstar
        (reePiStar reeDualParameter) = sOriginal := by
    apply Subtype.ext
    change reeStarPoint (reePiStar reeDualParameter).val = sOriginal.val
    rw [hReeSameFactor]
    exact hReeSPointValue

  have hReeBetaDecomposition (theta : Irr (reeN.subgroupOf reeH)) :
      VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta =
        VirtualFiberProduct.pullbackIrr reePiL
          (VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta) := by
    apply Irr.ext
    intro m
    simp only [VirtualFiberProduct.pullbackIrr_apply, reeLowerCoordinates,
      reePiL, reeFactorCoordinates, MulEquiv.symm_trans_apply]

  have hReeProductSeries (theta : Irr (reeN.subgroupOf reeH)) (htheta : theta ∈ reeSeries) :
      OriginalBDRActualTorusDataR57.rationalSeries P unitCoordinates 2 rootsID
        dict.roots.delta dict.tori reeDualParameter
        (VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta) := by
    have hfactor : OriginalBDRActualTorusDataR57.rationalSeries P
        unitCoordinates 2 rootsID factorDelta factorTori
        (reePiStar reeDualParameter)
        (VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta) := by
      have horiginal :
          VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta ∈
            originalSeries (FiniteModelFixedInclusionR12.fixedMap
              k iLstar FLstar FStar hFstar (reePiStar reeDualParameter)) := by
        exact Eq.mpr (congrArg
          (fun ss : fixedPoints k FStar =>
            VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta ∈
              originalSeries ss) hReeSameOriginal) htheta
      exact (congrArg (fun ss : Set (Irr (fixedPoints k E.sigmaM)) =>
        VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta ∈ ss)
          (hOriginalSeries (reePiStar reeDualParameter))).mp horiginal
    have hproduct := (hTaylor88 reeDualParameter hReePrimeToTwo
      (VirtualFiberProduct.pullbackIrr reeFactorCoordinates.symm theta)).mp hfactor
    exact (congrArg (fun beta =>
      OriginalBDRActualTorusDataR57.rationalSeries P unitCoordinates 2 rootsID
        dict.roots.delta dict.tori reeDualParameter beta)
      (hReeBetaDecomposition theta)).mpr hproduct

  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 50_AFTER_SERIES"
      (← IO.getStderr).flush
  have hReeNonemptyY0 : Nonempty (P.variety reeB0 reeQ0).obj.left :=
    ree_published_model_nonempty (F := F0) (k := k)
      hBackground hDescent hOrbit reeB0 reeQ0 reeR0 reeP0 P hSource
  obtain ⟨reeDim0, hReeDim0⟩ := hNatDimension0 reeQ0
    (P.variety reeB0 reeQ0).locallyOfFiniteType
    (P.variety reeB0 reeQ0).quasiCompact hReeNonemptyY0

  have hReeNonemptyY1 : Nonempty (P.variety reeB1 reeQ1).obj.left :=
    ree_published_model_nonempty (F := F0) (k := k)
      hBackground hDescent hOrbit reeB1 reeQ1 reeR1 reeP1 P hSource
  obtain ⟨reeDim1, hReeDim1⟩ := hNatDimension1 reeQ1
    (P.variety reeB1 reeQ1).locallyOfFiniteType
    (P.variety reeB1 reeQ1).quasiCompact hReeNonemptyY1

  -- LOCAL BLOCK C, after the fixed-original Taylor application.
  -- The one uniform shift is now fixed BEFORE theta and its series hypothesis.
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 60_AFTER_DIMENSIONS"
      (← IO.getStderr).flush
  have hReeRadical (theta : Irr (reeN.subgroupOf reeH)) (htheta : theta ∈ reeSeries) :
      FiniteBimoduleContractionR8.contract reeNormalTrace (theta : _ → ℂ) =
        fun n => (-1 : ℂ)^(reeDim0+reeDim1) *
          FiniteBimoduleContractionR8.contract reeSourceTrace (theta : _ → ℂ) n := by
    funext n
    refine (hReeConstantModelContraction theta n).trans ?_
    have hbdr := EvenDOriginalBDRContractionR58.raw_normal_contraction
      reeB0 reeB1 B0star B1star
      reeQ0 reeR0 reeP0 reeQ1 reeR1 reeP1
      reeCU0 reeCJ0 hReeCU0 hReeCJ0 reeCU1 reeCJ1 hReeCU1 hReeCJ1
      hReeRegular0.1 hReeRegular0.2.1 hReeRegular0.2.2
      hReeRegular1.1 hReeRegular1.2.1 hReeRegular1.2.2
      hBackground hDescent hOrbit P hSource Nat.prime_two C hSupport hIso hOrdinary
      unitCoordinates rootsID Tbase TbaseStar iTbase iTbaseStar RootIndex DualRootIndex
      dict reeDualParameter hReePrimeToTwo hReeFull
      (hNormalComparisonDomain reeDualParameter reeQ0 reeQ1)
      ell reeDim0 reeDim1 hReeDim0 hReeDim1
      (VirtualFiberProduct.pullbackIrr reeLowerCoordinates.symm theta)
      (hReeProductSeries theta htheta)
    refine (congrFun hbdr (reeUpperCoordinates n)).trans ?_
    exact congrArg (fun z : ℂ => (-1 : ℂ)^(reeDim0+reeDim1) * z)
      (hReeVaryingModelContraction theta n).symm

  -- LOCAL BLOCK D: the existing Raw consumer is called exactly once.
  -- Its signed uniqueness/covariance/Galois and original field/table hypotheses
  -- keep their original meanings. The caller supplies neither X/action nor
  -- hRadical: those have been constructed above on the actual original data.
  run_tac do
    let reeGoals ← Lean.Elab.Tactic.getGoals
    let reeMCtx ← Lean.getMCtx
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 70_AFTER_RADICAL"
      (← IO.getStderr).flush
      match reeGoals with
      | [] => IO.eprintln "REE_FINAL_CONTEXT status=no_goal"
      | reeGoal :: _ =>
        match reeMCtx.findDecl? reeGoal with
        | none => IO.eprintln s!"REE_FINAL_CONTEXT status=missing_goal goal={reeGoal.name}"
        | some reeGoalDecl =>
          let reeIds := reeGoalDecl.lctx.getFVarIds
          let reeTruncated := decide (reeIds.size > 512)
          IO.eprintln s!"REE_FINAL_CONTEXT status=present goal={reeGoal.name} total={reeIds.size} cap=512 truncated={reeTruncated}"
          for reeId in reeIds.toList.take 512 do
            match reeGoalDecl.lctx.find? reeId with
            | none => IO.eprintln s!"REE_FINAL_CONTEXT_ENTRY id={reeId.name} status=missing_local"
            | some reeDecl =>
              IO.eprintln s!"REE_FINAL_CONTEXT_ENTRY index={reeDecl.index} id={reeDecl.fvarId.name} user={reeDecl.userName} visibleLet={reeDecl.isLet (allowNondep := false)}"
      (← IO.getStderr).flush
  exact ReeG4OriginalRawOrdinaryR58.original_raw_data
    D F hQuotient E i hF h hf wordLength hpower phi chi hL P hProduct
    hLevi hBackground hDescent hOrbit hSource C hSupport hIso hOrdinary
    reeX ell reeAction reeSeries sign (reeDim0+reeDim1) hInt
    fieldExponent hFieldPositive hT hS hSigned hSeries hCovariance hGalois hReeRadical
  run_tac do
    liftM (m := IO) do
      IO.eprintln "REE_RADICAL_STAGE 80_AFTER_RAW_APPLICATION"
      (← IO.getStderr).flush

end Feit.ReeG4OriginalRadicalApplicationR59
