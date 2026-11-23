import Feit.E8OriginalGivenPrincipalMatchedCoreR60

/-! Diagnostic support only. Normal initialization registers the unique
attribute when this module is imported. The callback and direct commands
emit scalar labels; they do not inspect or modify theorem expressions. -/
open Lean Elab Command
set_option Elab.async false
set_option stderrAsMessages false

namespace Feit.E8GivenDeclarationPhaseProbeR61

/-- Emit one diagnostic line and flush stderr. -/
def emitPhase (label : String) : IO Unit := do
  IO.eprintln label
  (← IO.getStderr).flush

/-- The normal synchronous afterTypeChecking callback; not a pass certificate. -/
def onAfterTypeChecking (declaration : Name) (_syntax : Syntax)
    (_kind : AttributeKind) : AttrM Unit := do
  liftM (m := IO) (emitPhase s!"FEIT_E8_R61_PHASE AFTER_TYPE_CHECKING {declaration}")

/-- Direct CommandElabM I/O avoids run_cmd's saved-variable elaboration. -/
def commandPhase (label : String) : CommandElabM Unit := do
  liftM (m := IO) (emitPhase label)

initialize registerBuiltinAttribute {
  ref := `Feit.E8GivenDeclarationPhaseProbeR61.onAfterTypeChecking
  name := `feit_e8_r61_after_typechecking
  descr := "E8 R61 diagnostic callback after the normal synchronous addDecl path"
  applicationTime := AttributeApplicationTime.afterTypeChecking
  add := onAfterTypeChecking
}

elab (name := beforeSectionEnd) "feit_e8_r61_before_section_end" : command =>
  commandPhase "FEIT_E8_R61_PHASE BEFORE_SECTION_END"

elab (name := afterSectionEnd) "feit_e8_r61_after_section_end" : command =>
  commandPhase "FEIT_E8_R61_PHASE AFTER_SECTION_END"

end Feit.E8GivenDeclarationPhaseProbeR61
