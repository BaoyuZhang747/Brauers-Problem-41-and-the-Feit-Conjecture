import Feit.OddDOriginalCanonicalMatrixGeneratorsR67

/-! Bounded read-only stored-value diagnostic; no proof or acceptance export. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000
set_option pp.deepTerms false

run_cmd do
  let name := `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeAction
  let info ← getConstInfo name
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing exact primeAction stored VALUE"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
      !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
      !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
    throwError "Stored primeAction contains a placeholder or free variable"
  logInfo "MATRIX_PRIME_DIAGNOSTIC_FLAGS typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false acceptance=false"
  let rendered ← liftTermElabM do
    withOptions (fun opts => (opts.setBool `pp.all true).setBool `pp.proofs true) do
      return (← ppExpr value).pretty 100
  let renderedChars := rendered.toList
  let displayed := String.ofList (renderedChars.take 16384)
  let textCut := decide (renderedChars.length > 16384)
  let omissionGlyph := renderedChars.contains '⋯' || renderedChars.contains '…'
  logInfo m!"MATRIX_PRIME_VALUE_DISPLAY chars={renderedChars.length} textCut={textCut} omissionGlyph={omissionGlyph} ppSteps=5000 prettyPresentationOnly=true: {displayed}"
  let mut stack : List (Expr × Nat) := [(value, 0)]
  let mut names : Array Name := #[]
  let mut visited : Nat := 0
  let mut depthCut := false
  let mut nameCountCut := false
  let mut foundPositive := false
  let mut foundGram := false
  let positive := Lean.mkPrivateNameCore
    `Feit.OddDOriginalCanonicalMatrixGeneratorsR67
    `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.corrected_positive
  let gram := `Feit.OddDOriginalCanonicalMatrixGeneratorsR67.primeCorrection_gram
  for _ in [:4096] do
    match stack with
    | [] => break
    | (e, depth) :: rest =>
      stack := rest
      visited := visited + 1
      if depth > 256 then
        depthCut := true
      else
        match e with
        | .const n _ =>
          if n == positive then foundPositive := true
          if n == gram then foundGram := true
          unless names.contains n do
            if names.size < 64 then names := names.push n
            else nameCountCut := true
        | .app f a => stack := (f, depth+1) :: (a, depth+1) :: stack
        | .lam _ t b _ | .forallE _ t b _ =>
          stack := (t, depth+1) :: (b, depth+1) :: stack
        | .letE _ t v b _ =>
          stack := (t, depth+1) :: (v, depth+1) :: (b, depth+1) :: stack
        | .mdata _ b | .proj _ _ b => stack := (b, depth+1) :: stack
        | .bvar _ | .sort _ | .fvar _ | .mvar _ | .lit _ => pure ()
  for n in names do
    let chars := n.toString.toList
    let displayedName := String.ofList (chars.take 256)
    logInfo m!"MATRIX_PRIME_RAW_CONSTANT nameCut={decide (chars.length > 256)}: {displayedName}"
  logInfo m!"MATRIX_PRIME_RAW_SUMMARY visited={visited} pending={stack.length} nodeCut={!stack.isEmpty} depthCut={depthCut} nameCountCut={nameCountCut} names={names.size} foundPositive={foundPositive} foundGram={foundGram} unfoldedBodies=0 acceptance=false"
