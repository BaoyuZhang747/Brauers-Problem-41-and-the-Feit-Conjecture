import Feit.ReeCubicDiagnosticPhaseR54

/-! A separately authorized WORK-only later-prefix diagnostic.
The previous passed partial constant is imported rather than replayed.
No original matched relation, full-family coverage or raw-data population is claimed. -/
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

namespace Feit.ReeCubicDiagnosticCharacterR54

variable (L : Type) [Field L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (r : ℕ) [Fintype (fixed (pointEnd L sigma) r)]

private theorem odd_order (hr : 0 < r) (hodd : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      ((automorphism (pointEnd L sigma) r hr) ^ 2) r) :
    Odd (orderOf ((automorphism (pointEnd L sigma) r hr) ^ 2)) := by
  simpa only [A.order] using hodd

private theorem phase_power (r : ℕ) (hr : 0 < r)
    (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) :
    (((alpha r hr zeta hzeta e he : cyclotomicClosure) : ℂ) ^ r) =
      ((omega zeta e : K3) : ℂ) := by
  let toComplex : cyclotomicClosureˣ →* ℂ :=
    cyclotomicClosure.subtype.toMonoidHom.comp (Units.coeHom cyclotomicClosure)
  exact (map_pow toComplex (alpha r hr zeta hzeta e he) r).symm.trans
    (congrArg toComplex (alpha_spec r hr zeta hzeta e he).2)

/-- Supply the same actual character, invariance, order and literal
cubic scalar equation. q0, models and all raw families remain unapplied. -/
def partial_specialization (hr : 0 < r) (hodd : Odd r)
    (A : G2OriginalIsolatedOddR29.FieldRecognition
      ((automorphism (pointEnd L sigma) r hr) ^ 2) r)
    (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi.field = K3)
    (hinv : ∀ s, chi (((automorphism (pointEnd L sigma) r hr) ^ 2) s) = chi s)
    (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3)
    (e : ℕ) (he : e = 1 ∨ e = 2) :=
  ReeCubicDiagnosticPhaseR54.partial_specialization
    L G sigma r hr (odd_order L G sigma r hr hodd A) zeta hzeta e he
    chi hchi.le hinv r A.order (omega zeta e) (phase_power r hr zeta hzeta e he)

run_cmd do
  let info ← getConstInfo `Feit.ReeCubicDiagnosticCharacterR54.partial_specialization
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing diagnostic partial application"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !value.hasSorry && !value.hasSyntheticSorry &&
      !value.hasMVar && !value.hasLevelMVar do
    throwError "Diagnostic partial application has an unresolved variable or placeholder"
  logInfo "FEIT_WORK_DIAGNOSTIC_PASS LaterCharacter checked partial type and value; no original coverage credit"

end Feit.ReeCubicDiagnosticCharacterR54
