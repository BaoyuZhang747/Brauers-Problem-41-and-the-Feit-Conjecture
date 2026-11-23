import Feit.G2SplitOriginalOppositePairR31

/-! Reuse the exact generic full-actor finishing theorem already checked in R31.
Its telescope contains no toral/order-three/G2 source assumptions. The exact
private name is recorded in the actual parent ilean c22f90c2; actual parent
receipt16049a10 and source4d6eb42c are retained. No proof is reconstructed. -/
set_option Elab.async false
run_cmd Lean.Elab.Command.liftTermElabM do
  let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.Feit.G2SplitOriginalOppositePairR31 0) "Feit")
    "G2SplitOriginalOppositePairR31") "matched_of_extension"
  let aliasName := `Feit.E8InvertedOppositeFullActorReuseR50.matched_of_extension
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

set_option pp.maxSteps 20000 in
#check Feit.E8InvertedOppositeFullActorReuseR50.matched_of_extension
