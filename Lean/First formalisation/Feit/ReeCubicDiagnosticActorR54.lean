import Feit.ReeCubicRawUpperCoreR54

/-! Bounded WORK-only conversion diagnostic. This is a partial application
of the actually passed generic core, not the failed original caller.
No original result, family credit or raw-data population is asserted. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
set_option diagnostics true
set_option diagnostics.threshold 1000
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Feit AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11
open ReeCubicOriginalSourceR54

namespace Feit.ReeCubicDiagnosticActorR54

variable (L : Type) [Field L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (r : ℕ) [Fintype (fixed (pointEnd L sigma) r)]

/-- Add only the actual squared field automorphism to the same group.
The coefficient field, phase and all raw data remain generic. -/
def partial_specialization (hr : 0 < r) :=
  @ReeCubicOriginalSourceR54.Internal.GenericUpper.raw_upper_returns
    (fixed (pointEnd L sigma) r) inferInstance inferInstance
    ((automorphism (pointEnd L sigma) r hr) ^ 2)

run_cmd do
  let info ← getConstInfo `Feit.ReeCubicDiagnosticActorR54.partial_specialization
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing diagnostic partial application"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
      !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
    throwError "Diagnostic partial application has a placeholder"
  logInfo "FEIT_WORK_DIAGNOSTIC_PASS Actor checked partial type and value; no original coverage credit"

end Feit.ReeCubicDiagnosticActorR54
