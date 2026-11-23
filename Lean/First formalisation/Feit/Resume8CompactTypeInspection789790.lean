import Feit.AxiomGate
import Feit.TypeABlockMatrixRootsR8
import Feit.SourceOriginalLeviGeometryR8
import Feit.SourceOriginalLeviCaseConclusionsR8

set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
set_option maxHeartbeats 2000000
noncomputable section
#check @Feit.TypeABlockMatrixRootsR8.diagonal_val
#check @Feit.TypeABlockMatrixRootsR8.rootHom_injective
#check @Feit.TypeABlockMatrixRootsR8.diagonal_mem
#check @Feit.TypeABlockMatrixRootsR8.rootHom_mem
#check @Feit.TypeABlockMatrixRootsR8.diagonal_root_commute
#check @Feit.TypeABlockMatrixRootsR8.diagonal_conjugates_root
#check @Feit.TypeABlockMatrixRootsR8.coroot_diagonal_mem
#check @Feit.TypeABlockMatrixRootsR8.coroot_root_evaluation
#check @Feit.TypeABlockMatrixRootsR8.diagonal
#check @Feit.TypeABlockMatrixRootsR8.rootHom
#check @Feit.SourceOriginalLeviGeometryR8.orbit_separation
#check @Feit.SourceOriginalLeviGeometryR8.Linear.geometry
#check @Feit.SourceOriginalLeviGeometryR8.Linear.label_geometry
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.geometry
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.label_geometry
#check @Feit.SourceOriginalLeviCaseConclusionsR8.retaining
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Linear.all_constituents_with_original_levi
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.all_constituents_with_original_levi
#check @Feit.SourceOriginalLeviGeometryR8.Linear.torusFintype
#check @Feit.SourceOriginalLeviGeometryR8.Linear.Proper
#check @Feit.SourceOriginalLeviGeometryR8.Linear.Geometry
#check @Feit.SourceOriginalLeviGeometryR8.Linear.LabelGeometry
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.torusFintype
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.Proper
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.Geometry
#check @Feit.SourceOriginalLeviGeometryR8.Unitary.LabelGeometry
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Retaining
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Linear.torusFintype
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.torusFintype
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.finiteSU
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.finiteGU
#check @Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.finiteLevi

#print Feit.SourceOriginalLeviCaseConclusionsR8.Retaining
#print Feit.SourceOriginalLeviGeometryR8.Linear.Proper
#print Feit.SourceOriginalLeviGeometryR8.Linear.Geometry
#print Feit.SourceOriginalLeviGeometryR8.Linear.LabelGeometry
#print Feit.SourceOriginalLeviGeometryR8.Unitary.Proper
#print Feit.SourceOriginalLeviGeometryR8.Unitary.Geometry
#print Feit.SourceOriginalLeviGeometryR8.Unitary.LabelGeometry

/-! Inspection only: delta-expand exactly the seven new transparent
proposition definitions in the actual elaborated theorem type. This exposes
the inferred old payload, including its existential/case/Brauer clauses.
It does not unfold the proof or change any theorem or strict gate. -/
open Lean Meta Elab Command
elab "feit_inspect_levi_retaining_type " target:ident : command => do
  let declaration ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo target
  unless declaration == ``Feit.SourceOriginalLeviCaseConclusionsR8.Linear.all_constituents_with_original_levi ||
      declaration == ``Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.all_constituents_with_original_levi do
    throwError "Unexpected retaining type target: {declaration}"
  liftTermElabM do
    let info ← getConstInfo declaration
    let names : Array Name := #[
      ``Feit.SourceOriginalLeviCaseConclusionsR8.Retaining,
      ``Feit.SourceOriginalLeviGeometryR8.Linear.Proper,
      ``Feit.SourceOriginalLeviGeometryR8.Linear.Geometry,
      ``Feit.SourceOriginalLeviGeometryR8.Linear.LabelGeometry,
      ``Feit.SourceOriginalLeviGeometryR8.Unitary.Proper,
      ``Feit.SourceOriginalLeviGeometryR8.Unitary.Geometry,
      ``Feit.SourceOriginalLeviGeometryR8.Unitary.LabelGeometry]
    let expanded ← deltaExpand info.type (fun name => names.contains name)
    logInfo m!"FEIT_EXPANDED_RETAINING_TYPE {declaration}: {expanded}"

feit_inspect_levi_retaining_type Feit.SourceOriginalLeviCaseConclusionsR8.Linear.all_constituents_with_original_levi
feit_inspect_levi_retaining_type Feit.SourceOriginalLeviCaseConclusionsR8.Unitary.all_constituents_with_original_levi
