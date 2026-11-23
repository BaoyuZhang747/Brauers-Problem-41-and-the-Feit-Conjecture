import Feit.AxiomGate
import Feit.EvenDOriginalLeviDLFullCallerR57

/-! Output-only recovery of the stored inferred telescope omitted by the
already passed first own's whole-type printers. No mathematical declaration,
new theorem, repeated full-module audit or passed mathematical replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  liftTermElabM do
    let target := `Feit.EvenDOriginalLeviDLFullCallerR57.original_dl_full_stabilizer
    let info ← getConstInfo target
    unless ← isProp info.type do
      throwError "Expected proof-valued proposition type for {target}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Unexpected placeholder in the passed stored type"
    forallTelescope info.type fun binders conclusion => do
      let mut names : Array Name := #[]
      for binder in binders do
        let localDecl ← getFVarLocalDecl binder
        names := names.push localDecl.userName
        logInfo m!"FEIT_LOCAL_BINDER {names.size} {localDecl.userName}: {localDecl.type}"
      for required in #[`hRadical, `chi, `sign, `hUnique, `hStable, `hCovariance,
          `hGalois, `hproper, `hcentre, `hchi, `hfull, `hBrauer] do
        unless names.contains required do
          throwError "Missing intended residual binder {required}"
      for removed in #[`leviRadical, `hLevi] do
        if names.contains removed then
          throwError "Constructed Levi input is still a supplied binder: {removed}"
      logInfo m!"FEIT_LOCAL_CONCLUSION {conclusion}"
      logInfo m!"FEIT_RESIDUAL_TELESCOPE_COMPLETE {target}: {binders.size} binders; intended residual names present; two constructed Levi inputs absent"
