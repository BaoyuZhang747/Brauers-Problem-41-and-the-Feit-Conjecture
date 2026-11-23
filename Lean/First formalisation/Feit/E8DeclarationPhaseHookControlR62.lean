import Feit.E8GivenDeclarationPhaseProbeR61

/-! Diagnostic control only: exercise the already accepted imported hook and
direct section markers on a tiny private declaration. No E8 result is asserted. -/
set_option Elab.async false
set_option stderrAsMessages false

namespace Feit.E8DeclarationPhaseHookControlR62
section HookControl

@[feit_e8_r61_after_typechecking]
private theorem hook_control (n : Nat) : n = n := by
  rfl

feit_e8_r61_before_section_end

end HookControl

feit_e8_r61_after_section_end

end Feit.E8DeclarationPhaseHookControlR62
