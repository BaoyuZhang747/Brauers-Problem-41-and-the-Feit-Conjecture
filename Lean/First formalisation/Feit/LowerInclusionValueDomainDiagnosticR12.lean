import Feit.SourceChosenLeviLinearTransportInclusionR12
import Feit.EquivalenceInclusionValueR12
import Feit.GroupSchemeNormTransportR12
import Lean

/-! DIAGNOSTIC ONLY. Elaborate the exact generic value theorem only through
its actual pointMap argument. Do not supply h or q, and do not construct the
failed full value proof. A successful partial definition is not a lower-value
conclusion. Compare stored raw types below without reduction or defeq. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000

namespace Feit.LowerInclusionValueDomainDiagnosticR12
attribute [local instance] SourceLeviSkewPointNaturalityR10.overFiniteLimits
  SourceLeviSkewPointNaturalityR10.groupFiniteLimits
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 FiniteFieldFixedMatricesR3
open SourceOptionalWordMatrixR8 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable [Algebra (ZMod p) F]
open SourceLinearFixedReindexR6

variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hgraph : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

local notation "W" => ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) d n lam z.val hgraph
local notation "LL" => SourceLinearRationalWeightSubgroupR6.rationalL F L d n lam hn hLang W
local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang W
local notation "Ext" => StandardLinearRegularExtensionR8.Extension F n p
local notation "reg" => StandardLinearRegularExtensionR8.regular F n p
local notation "sp" => StandardLinearRegularExtensionR8.special F n p
local notation "actG" => StandardLinearRegularMatrixR8.regularGAction F n p
local notation "s" => SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang

variable (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (hn3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
local notation "E0" => StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using hn3) chi
local notation "r0" => Nat.card E0
variable (k : ℕ)
variable (c1 : fixedTorus (scalarFrobenius F L) 1)
  (hc1 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c1.val*ScalarLabelOptionalFieldR7.unitAction L false (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
  (c2 : fixedTorus (scalarFrobenius F L) 1)
  (hc2 : ∀x,weight L (scalarFrobenius F L) d n lam
    (c2.val*ScalarLabelOptionalFieldR7.unitAction L true (iterateFrobeniusEquiv L p 0) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "a" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn false k c1 hc1 hLang : Ext)
local notation "t" => (SourceLinearRegularSourceWordR8.sourceWord F L p d n lam hn true 0 c2 hc2 hLang : Ext)
local notation "B0" => SourceLinearRegularWordCoverR8.B0 F L d n lam hn hLang W p a t
local notation "pi" => StandardLinearRegularPreferredR8.fieldProjection F n p
local notation "right" => StandardLinearRegularPreferredR8.right F n p
local notation "field" => MonoidHom.snd (Multiplicative (ZMod 2)) (F≃ₐ[ZMod p]F)

local notation "act" => StandardLinearRegularExtensionR8.action F n p
local notation "BB" => SourceLinearRegularCharacterCoverR8.B F L d n lam hn hLang W p chi a t

local notation "Q" => (SourceLinearMixedRegularFieldImageR8.fieldImage F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi : Subgroup (F≃ₐ[ZMod p]F))
local notation "J1" => SourceLinearMixedRegularFieldImageR8.B1 F L p d n lam hn hLang z hgraph k c1 hc1 c2 hc2 chi

local notation "r" => Nat.card Q
local notation "B00" => SourceLinearB00AlgebraicActionR8.subgroup F L p d n lam hn hLang W c2 hc2
local notation "Kact" => SourceB00SchemeActionR8.Linear.action F L p d n lam hn hLang W c2 hc2
local notation "Uact" => SourceLinearB00StrictSchemeR8.strictAction F L p d n lam hn hLang z hgraph c2 hc2
local notation "ui" => SourceLinearB00StrictSchemeR8.inclusion F L d n lam hn hLang z hgraph
local notation "psiOf" => StandardRegularPrimeSchemeR8.Linear.morphism F L n p
local notation "Fscheme" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1


local notation "H" => (J1).subgroupOf BB


local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq
local notation "phi" => (act).comp (BB).subtype
local notation "KH" => SourceMixedQuotientSchemeR8.Linear.action (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)


local notation "hW" => SourceLinearCentralizerLangR7.graph_fibers F L d n lam z.val hgraph
local notation "WF" => W ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "C0" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "M" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) WF
local notation "j" => SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C0
local notation "FM" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq W hW
local notation "e0" => SourceLeviSchemeFixedPointsR8.Linear.originalEquiv F L d n lam hn hLang p f hq W hW
local notation "KM" => SourceSelectedLeviImageR8.Linear.lowerAction (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2)
local notation "psiM" => SourceSelectedLeviImageR8.Linear.lowerWord (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang) (z:=z) (hgraph:=hgraph) (chi:=chi) (k:=k) (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) (hKL:=hKL) (hn3:=hn3)

run_cmd Lean.logInfo "BEGIN diagnostic partial application; no h or q will be supplied"

include hq hKL hPerfect hSimple hn3 in
def value_before_h (hk : k=f/Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa only [Fintype.card_fin] using hn3) chi)) (x : BB) (l : LL) (b : Bool)
    (heq : x.val=reg l.val*t^(if b then 1 else 0)*a^(r0/r))
    (hw : x.val=StandardLinearRegularWordR8.word F n p x.val.left (if b then 1 else 0) (f/r)) (m : ℕ)
    (hpower : (End.of (psiOf x.val.left b (f/r)))^(m+1)=
      Fscheme ≫ (KH (CyclicQuotientActionExtension.powerElement H x)).hom) :=
  let eM := SourceChosenLeviSkewLinearEquivR10.fixedEquiv
      (F:=F) (L:=L) (p:=p) (d:=d) (n:=n) (lam:=lam) (hn:=hn) (hLang:=hLang)
      (z:=z) (hgraph:=hgraph) (hKL:=hKL) (hPerfect:=hPerfect) (hSimple:=hSimple)
      (hn3:=hn3) (f:=f) (hq:=hq) (chi:=chi) (k:=k)
      (c1:=c1) (hc1:=hc1) (c2:=c2) (hc2:=hc2) hk x l b heq hw m hpower
  let eG := StandardSpecialSkewFixedPointsR8.Linear.originalEquiv F L n p f hq m
      (KH (CyclicQuotientActionExtension.powerElement H x))
      (End.of (psiOf x.val.left b (f/r))) hpower
  EquivalenceInclusionValueR12.inclusion_value _ _ eM eG (MM).subtype
    (GroupSchemeNormTransportR12.pointMap L
      (SkewEndomorphismNaturalityR8.productMap j (m+1)))

end Feit.LowerInclusionValueDomainDiagnosticR12

open Lean Elab Command Meta
namespace Feit.LowerInclusionValueDomainDiagnosticR12.Report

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
  ⟨status, clip 700 detail, remaining⟩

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


private def report (label : String) (a b : Expr) : Array String :=
  let raw := compareWork false 8192 [.expr "root" 0 a b]
  let erased := compareWork true 8192 [.expr "root" 0 a b]
  #[clip 1000 s!"COMPARE {label}: raw={raw.status} visited={8192-raw.remaining} {raw.detail}",
    clip 1000 s!"COMPARE {label}: binder_erased={erased.status} visited={8192-erased.remaining} {erased.detail}"]

private structure Binder where
  name : Name
  type : Expr
  info : BinderInfo
  deriving Inhabited

-- Stop after exactly the forty source inputs, retaining the remaining forall.
private def peelPrefix : Nat → Expr → Array Binder → Except String (Array Binder × Expr)
  | 0, e, bs => .ok (bs, e)
  | n+1, .forallE nm ty body bi, bs => peelPrefix n body (bs.push ⟨nm,ty,bi⟩)
  | _+1, _, _ => .error "missing raw forall or unexpected telescope node"

private def readType (name : Name) : MetaM (Array Binder × Expr) := do
  let env ← getEnv
  let some info := env.find? name | throwError "Missing exact target {name}"
  if !info.levelParams.isEmpty || info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
    throwError "Unexpected universes or non-closed stored type: {name}"
  let .ok pair := peelPrefix 40 info.type #[] | throwError "Unexpected raw telescope: {name}"
  return pair

private def eqParts (e : Expr) : MetaM (Expr × Expr × Expr) := do
  match spine 8 e [] with
  | some (.const n _, [ty,a,b]) =>
    if n == ``Eq then return (ty,a,b) else throwError "Conclusion head is not raw Eq"
  | _ => throwError "Conclusion is not a raw three-argument Eq"

-- No names are used to substitute instances. These checks only reject an
-- unexpected explicit-input ordering; all forty raw domains are compared.
private def expectedNames : Array String :=
  #["F","L","*","*","*","*","*","*","p","*","*","d","n","*", "lam","hn","hLang","*",
    "z","hgraph","hKL","hPerfect","hSimple","hn3","f","hq","chi","k","c1","hc1","c2","hc2",
    "hk","x","l","b","heq","hw","m","hpower"]

private def endpointReport (label : String) (a b : Expr) : Array String :=
  let rows := report label a b
  match spine 64 a [], spine 64 b [] with
  | some (ah,aa), some (bh,ba) =>
    Id.run do
      let mut rows := rows ++ report (label ++ ".head") ah bh
      rows := rows.push s!"SPINES {label} leftArgs={aa.length} rightArgs={ba.length}; first8 only"
      for i in [:min 8 (min aa.length ba.length)] do
        rows := rows ++ report s!"{label}.arg[{i}]" aa.toArray[i]! ba.toArray[i]!
      if aa.length > 8 || ba.length > 8 then
        rows := rows.push s!"SPINE_ARGUMENT_REPORT_TRUNCATED {label} at8"
      return rows
  | _, _ => rows.push ("SPINE_BUDGET_EXHAUSTED " ++ label)

private def compareWitness (partialRest namedRest : Expr) (xs : Array Expr)
    (rows : Array String) : MetaM (Array String) := do
  let p := partialRest.instantiateRev xs
  let n := namedRest.instantiateRev xs
  if p.hasMVar || n.hasMVar || p.hasLooseBVars || n.hasLooseBVars then
    throwError "Invalid outer-context substitution"
  let .forallE hn hd afterH _ := p | throwError "Partial type does not begin with raw h binder"
  if hn != `h then throwError "Unexpected first remaining partial binder (expected h)"
  let .forallE qn _ _ _ := afterH | throwError "Partial type lacks raw q after h"
  if qn != `q then throwError "Unexpected second remaining partial binder (expected q)"
  let rows := rows.push "PARTIAL_CHECKED through f only; h/q remain unsupplied; no value theorem concluded"
  let rows := rows ++ report "whole-h-domain-vs-named119" hd n
  let .forallE _ gd gb gi := hd | throwError "h domain is not raw forall g"
  let .forallE _ nd nb _ := n | throwError "Named119 residual type is not raw forall g"
  let rows := rows ++ report "g-domain" gd nd
  -- This introduces the actual expected g type without running isClass? or whnf.
  -- The named expression is substituted syntactically into the same context;
  -- differing/UNKNOWN domains do not certify a well-typed named application.
  withLocalDeclNoLocalInstanceUpdate `valueDiagnosticG gi gd fun g => do
    let (pc,pl,pr) ← eqParts (gb.instantiate1 g)
    let (nc,nl,nr) ← eqParts (nb.instantiate1 g)
    let rows := rows ++ report "Eq-carrier" pc nc
    let rows := rows ++ endpointReport "expectedLHS-vs-namedLHS" pl nl
    let rows := rows ++ endpointReport "expectedRHS-vs-namedRHS" pr nr
    return rows.push "END diagnostic: structural differences/UNKNOWN are not defeq decisions, mathematical mismatches, or OOM causes"

private def withRawContext (pb nb : Array Binder) (pr nr : Expr) :
    Nat → Array Expr → Array String → MetaM (Array String)
  | 0, xs, rows => compareWitness pr nr xs rows
  | fuel+1, xs, rows => do
    let i := xs.size
    if i >= 40 then throwError "Context exceeded fixed40 bound"
    let p := pb[i]!
    let n := nb[i]!
    let expected := expectedNames[i]!
    if expected == "*" then
      if p.info != .instImplicit || n.info != .instImplicit then
        throwError "Unexpected implicit instance position {i}"
    else if p.name.toString != expected || n.name.toString != expected then
      throwError "Unexpected explicit-input ordering {i}"
    if p.type.looseBVarRange > i || n.type.looseBVarRange > i then
      throwError "Domain escapes prefix {i}"
    let pd := p.type.instantiateRev xs
    let nd := n.type.instantiateRev xs
    if pd.hasMVar || nd.hasMVar || pd.hasLooseBVars || nd.hasLooseBVars then
      throwError "Invalid context domain {i}"
    let rows := rows.push (clip 700 s!"INPUT[{i}] partial={p.name} named={n.name} binderInfoSame={p.info == n.info}")
    let rows := rows ++ report s!"outer-domain[{i}]" pd nd
    -- Exact stored partial-domain context; no local-instance discovery/reduction.
    withLocalDeclNoLocalInstanceUpdate p.name p.info pd fun x =>
      withRawContext pb nb pr nr fuel (xs.push x) rows

run_cmd liftTermElabM do
  let (pb,pr) ← readType ``Feit.LowerInclusionValueDomainDiagnosticR12.value_before_h
  let (nb,nr) ← readType ``Feit.SourceChosenLeviLinearAlignedNamedInclusionR12.raw_fixedEquiv_inclusion
  let rows := #["SCHEMA lower-value-before-h-v1; typed partial declaration, then raw stored-type comparison",
    "LIMITS per comparison8192nodes/depth128; app spine64; universeArity8; endpoint first8args; total output60000chars",
    "MAPPING named119 outer[0..39] -> partial outer[0..39]; expected names checked, instance identities never inferred by spelling",
    "No h/q application, reduction, whnf, isDefEq, inferType, unsafe shortcuts, or enormous proof pretty-print in this report",
    "UNKNOWN and truncation remain explicit; cached Expr.hash is only a noncryptographic fingerprint"]
  let rows ← withRawContext pb nb pr nr 40 #[] rows
  if rows.size > 180 then throwError "Unexpected report row count exceeds180"
  logInfo m!"{clip 60000 (String.intercalate "\n" rows.toList)}"

end Feit.LowerInclusionValueDomainDiagnosticR12.Report
