import Feit.AxiomGate
import Feit.CarterSplitRootCarrierR14

open Lean Elab Command
set_option pp.maxSteps 1000000

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.CarterSplitRootCarrierR14
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Expected selected original module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing original serialized module data"
  let targets : Array Name := #[`Feit.CarterSplitRootCarrierR14.BNSubgroups, `Feit.CarterSplitRootCarrierR14.BNSubgroups.instNormalSubtypeMemSubgroupNSubgroupOfB, `Feit.CarterSplitRootCarrierR14.BNSubgroups.W, `Feit.CarterSplitRootCarrierR14.BNSubgroups.T, `Feit.CarterSplitRootCarrierR14.RootCoordinates, `Feit.CarterSplitRootCarrierR14.RootCoordinates.act, `Feit.CarterSplitRootCarrierR14.RootCoordinates.representative, `Feit.CarterSplitRootCarrierR14.RootCoordinates.conjugate, `Feit.CarterSplitRootCarrierR14.RootCoordinates.rightConjugate, `Feit.CarterSplitRootCarrierR14.RootCoordinates.negativeU, `Feit.CarterSplitRootCarrierR14.RootCoordinates.simpleRootGroup, `Feit.CarterSplitRootCarrierR14.RootCoordinates.rootGroup, `Feit.CarterSplitRootCarrierR14.RootCoordinates.inversionU, `Feit.CarterSplitRootCarrierR14.RootCoordinates.rootSpan, `Feit.CarterSplitRootCarrierR14.RootCoordinates.rootsIn, `Feit.CarterSplitRootCarrierR14.RootCoordinates.generatedRoots, `Feit.CarterSplitRootCarrierR14.RootCoordinates.levi, `Feit.CarterSplitRootCarrierR14.RootCoordinates.radical, `Feit.CarterSplitRootCarrierR14.RootCoordinates.parabolic, `Feit.CarterSplitRootCarrierR14.RootCoordinates.imageSimple, `Feit.CarterSplitRootCarrierR14.RootCoordinates.doubleCoset, `Feit.CarterSplitRootCarrierR14.SplitBNAxioms, `Feit.CarterSplitRootCarrierR14.CoherentLifts, `Feit.CarterSplitRootCarrierR14.orderedRootProduct, `Feit.CarterSplitRootCarrierR14.OrderedCommutators, `Feit.CarterSplitRootCarrierR14.LeviSplit, `Feit.CarterSplitRootCarrierR14.LeviSplit.projection, `Feit.CarterSplitRootCarrierR14.localRadical, `Feit.CarterSplitRootCarrierR14.localParabolic, `Feit.CarterSplitRootCarrierR14.Cuspidal, `Feit.CarterSplitRootCarrierR14.localInclusion, `Feit.CarterSplitRootCarrierR14.pairStabilizes, `Feit.CarterSplitRootCarrierR14.StructuralDomain, `Feit.CarterSplitRootCarrierR14.RootCoordinates.reducedU, `Feit.CarterSplitRootCarrierR14.FullToReducedGeometry, `Feit.CarterSplitRootCarrierR14.AdditiveRootProduct, `Feit.CarterSplitRootCarrierR14.ReducedGeometrySignature, `Feit.CarterSplitRootCarrierR14.AdditiveGeometrySignature]
  let direct : Array Name := #[`Feit.CarterSplitRootCarrierR14.BNSubgroups.instNormalSubtypeMemSubgroupNSubgroupOfB]
  let structures : Array Name := #[`Feit.CarterSplitRootCarrierR14.BNSubgroups, `Feit.CarterSplitRootCarrierR14.RootCoordinates, `Feit.CarterSplitRootCarrierR14.SplitBNAxioms, `Feit.CarterSplitRootCarrierR14.LeviSplit]
  for declaration in moduleData.constNames do
    logInfo m!"FEIT_SEMANTIC_OWN_NAME {moduleName} {declaration}"
  for target in targets do
    unless moduleData.constNames.contains target do
      throwError "Target is not owned by selected serialized module: {target}"
    liftTermElabM do
      withOptions (fun o => (((((o.setBool `pp.all true).setBool `pp.explicit true).setBool `pp.universes true).setBool `pp.proofs true).setBool `pp.deepTerms true).setBool `pp.fullNames true) do
        let info ← getConstInfo target
        logInfo m!"FEIT_SEMANTIC_TYPE {target}: {info.type}"
        if !direct.contains target then
          if structures.contains target then
            let some structureInfo := getStructureInfo? environment target
              | throwError "Expected actual structure metadata: {target}"
            let .inductInfo inductiveInfo := info
              | throwError "Structure is not an actual inductive declaration: {target}"
            unless structureInfo.parentInfo.isEmpty do
              throwError "Unexpected inherited structure; explicit review required: {target}"
            logInfo m!"FEIT_SEMANTIC_STRUCTURE {target}: {inductiveInfo.ctors.length} constructors {structureInfo.fieldNames.size} fields"
            for constructor in inductiveInfo.ctors do
              unless moduleData.constNames.contains constructor do
                throwError "Constructor is not owned by selected module: {constructor}"
              let constructorInfo ← getConstInfo constructor
              logInfo m!"FEIT_SEMANTIC_CONSTRUCTOR {target} {constructor}: {constructorInfo.type}"
            for field in structureInfo.fieldNames do
              let some fieldInfo := getFieldInfo? environment target field
                | throwError "Missing actual structure field metadata: {target} {field}"
              let projection := fieldInfo.projFn
              unless moduleData.constNames.contains projection do
                throwError "Projection is not owned by selected module: {projection}"
              let projectionInfo ← getConstInfo projection
              logInfo m!"FEIT_SEMANTIC_FIELD {target} {projection}: {projectionInfo.type}"
          else
            let .defnInfo definitionInfo := info
              | throwError "Expected transparent actual definition: {target}"
            logInfo m!"FEIT_SEMANTIC_VALUE {target}: {definitionInfo.value}"
  logInfo m!"FEIT_SEMANTIC_COMPLETE {moduleName}: {targets.size} targets {structures.size} structures"
