import Feit.AxiomGate
import Feit.CarterOriginalBaseFactProposalsR14

open Lean Elab Command
set_option pp.maxSteps 1000000

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.CarterOriginalBaseFactProposalsR14
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Expected selected original module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing original serialized module data"
  let targets : Array Name := #[`Feit.CarterOriginalBaseFactProposalsR14.RootTransporterCorrespondence, `Feit.CarterOriginalBaseFactProposalsR14.reversedSuffixRoots, `Feit.CarterOriginalBaseFactProposalsR14.ReducedWordProduct, `Feit.CarterOriginalBaseFactProposalsR14.StandardLeviFacts, `Feit.CarterOriginalBaseFactProposalsR14.StandardLeviSplits, `Feit.CarterOriginalBaseFactProposalsR14.StandardLongestChoices, `Feit.CarterOriginalBaseFactProposalsR14.standardWall, `Feit.CarterOriginalBaseFactProposalsR14.standardInflated, `Feit.CarterOriginalBaseFactProposalsR14.standardInducedSpace, `Feit.CarterOriginalBaseFactProposalsR14.standardRankOneCharacter, `Feit.CarterOriginalBaseFactProposalsR14.ExactlyTwo, `Feit.CarterOriginalBaseFactProposalsR14.ExactlyTwoEqualDegrees, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseTwoConstituents, `Feit.CarterOriginalBaseFactProposalsR14.RawReverseAt, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseUnramifiedRawReverse, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseEqualDegreeRawReverse, `Feit.CarterOriginalBaseFactProposalsR14.RootTransporterSignature, `Feit.CarterOriginalBaseFactProposalsR14.ReducedWordProductSignature, `Feit.CarterOriginalBaseFactProposalsR14.StandardLeviSignature, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseTwoSignature, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseUnramifiedSignature, `Feit.CarterOriginalBaseFactProposalsR14.FixedBaseEqualDegreeSignature]
  let direct : Array Name := #[]
  let structures : Array Name := #[`Feit.CarterOriginalBaseFactProposalsR14.StandardLeviFacts, `Feit.CarterOriginalBaseFactProposalsR14.StandardLeviSplits, `Feit.CarterOriginalBaseFactProposalsR14.StandardLongestChoices]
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
