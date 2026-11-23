import Feit.TypeALinearNoGraphMatchedR44

/-! Public reuse of one immutable checked internal coordinate join.
The exact private name is read from the passed module's .ilean inventory.
Original source e5776d381885a4ef3a0dfd11766149d163b0167bad87add2b9c3dcb7c66f0ed2;
passed receipt c866994946bf67eb086588a7186b61f518f4627f4309b739c691f19d0002210f.
This alias is not a new mathematical result and replays no proof. -/

set_option Elab.async false

run_cmd Lean.Elab.Command.liftTermElabM do
  let originalName := Lean.Name.str (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.Feit.TypeALinearNoGraphMatchedR44 0) "Feit")
    "TypeALinearNoGraphMatchedR44") "matched_from_original_contraction"
  let aliasName := `Feit.TypeAOriginalContractionReuseR44.matched_from_original_contraction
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
