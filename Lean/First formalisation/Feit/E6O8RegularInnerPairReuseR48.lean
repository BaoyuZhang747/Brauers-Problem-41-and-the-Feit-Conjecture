import Feit.E6O8RegularPairConclusionR46

/-! Exact reuse of the actual regular-Levi inner-pair theorem.
The private name is pinned by the actual parent's .ilean inventory.
Parent source 6e63d0e6183af6a574ee043894fd26bbf6c8c661c31e3408dfb83db74fa13567;
receipt e196fe5cd507fc10415eda3000ac478de11dc346f96b5d56bf16ebd33fed5425.
This alias reuses the same checked constant, telescope and universes;
no new mathematical assertion or proof reconstruction. -/

set_option Elab.async false

run_cmd Lean.Elab.Command.liftTermElabM do
  let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.Feit.E6O8RegularPairConclusionR46 0) "Feit")
    "E6O8RegularPairConclusionR46") "checked_inner_pair"
  let aliasName := `Feit.E6O8RegularInnerPairReuseR48.checked_inner_pair
  let .thmInfo original ← Lean.getConstInfo originalName
    | throwError "Expected the inventoried checked original theorem"
  if Lean.debug.skipKernelTC.get (← Lean.getOptions) then
    throwError "Kernel checking must remain enabled"
  let value := Lean.mkConst originalName (original.levelParams.map Lean.Level.param)
  Lean.addDecl (.thmDecl { name := aliasName, levelParams := original.levelParams, type := original.type, value := value }) (forceExpose := true)
  let .thmInfo reused ← Lean.getConstInfo aliasName
    | throwError "Expected a theorem alias"
  unless reused.levelParams == original.levelParams && reused.type == original.type do
    throwError "The alias changed the exact original type or universe parameters"
  unless reused.value == value do
    throwError "The alias is not exactly the original checked theorem constant"

#check Feit.E6O8RegularInnerPairReuseR48.checked_inner_pair
