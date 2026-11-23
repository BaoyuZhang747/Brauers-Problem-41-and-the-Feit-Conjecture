import Feit.AxiomGate
import Feit.E6TwoOriginalCOMP4HalfPowersR69

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.proofs true
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E6TwoOriginalCOMP4HalfPowersOwnR69
open E6TwoOriginalCOMP4HalfPowersR69

/- Complete fixed-data/contract backprojections, not runtime TYPE captures.
Every1162 numeric entries are independently source-reviewed before native.
No positive proof-occurrence scanner substitutes for these whole comparisons. -/
private def expected_extensionPowerTwoData : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 8, 8, 10, 10, 12, 12, 3, 3, 3,
   3, 5, 5, 6, 3, 5, 5, 5, 5, 6, 7, 7, 5, 7, 7, 32,
   32, 8, 8, 10, 10, 8, 8, 12, 12, 10, 10, 8, 12, 12, 10, 10,
   12, 12, 51, 51, 53, 53, 14, 16, 16, 17, 17, 18, 18, 20, 21, 24,
   24, 26, 24, 24, 26, 27, 31, 31, 73, 73, 75, 75, 32, 32, 32, 32,
   81, 81, 34, 40, 36, 36, 34, 40, 36, 36, 38, 38, 39, 45, 45, 46,
   38, 38, 38, 40, 42, 42, 47, 47, 49, 49, 50, 50, 45, 45, 46, 49,
   49, 114, 114, 51, 51, 53, 53, 120, 120, 122, 122, 59, 59, 64, 64, 66,
   67, 67, 69, 132, 132, 134, 134, 73, 73, 75, 75, 73, 73, 142, 142, 77,
   77, 79, 79, 148, 148, 150, 150, 81, 81, 89, 89, 85, 85, 87, 91, 91,
   93, 116, 116, 117, 118, 118, 120, 120, 122, 122, 171, 171, 173, 173, 1, 1,
   1, 1, 5, 5, 5, 5, 3, 3, 5, 5, 5, 5, 7, 7, 8, 8,
   10, 10, 8, 8, 12, 12, 10, 10, 12, 12, 19, 14, 14, 24, 24, 16,
   16, 19, 24, 24, 18, 18, 24, 24, 25, 27, 27, 31, 32, 32, 32, 32,
   38, 38, 42, 42, 42, 42, 45, 45, 38, 38, 36, 36, 38, 38, 42, 42,
   40, 40, 45, 45, 42, 42, 49, 49, 51, 51, 53, 53, 53, 53, 58, 58,
   58, 64, 64, 67, 67, 73, 73, 75, 75, 75, 75, 79, 79, 79, 79, 95,
   83, 83, 85, 85, 92, 91, 91, 89, 89, 95, 109, 109, 110, 110, 103, 103,
   114, 114, 116, 116, 118, 118, 120, 120, 122, 122, 122, 122, 124, 124, 132, 132,
   134, 134, 140, 140, 144, 144, 148, 148, 150, 150, 158, 158, 163, 163, 167, 167]

private def expected_extensionPowerSevenData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 1, 2, 1, 2, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
   113, 114, 115, 5, 6, 3, 4, 120, 121, 122, 123, 124, 125, 126, 127, 128,
   129, 130, 131, 134, 135, 132, 133, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 147, 10, 11, 8, 9, 152, 153, 154, 155, 156, 157, 158, 159, 160,
   161, 18, 19, 20, 14, 15, 167, 168, 169, 170, 171, 172, 32, 33, 175, 176,
   177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 175, 176, 175, 176, 177, 178, 256, 255,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288,
   289, 290, 181, 182, 183, 184, 295, 296, 297, 298, 299, 300, 302, 301, 305, 306,
   303, 304, 307, 308, 309, 310, 193, 194, 191, 192, 316, 315, 203, 203, 319, 320]

private def expected_extensionPowerSeventeenData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
   33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
   81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113,
   112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128,
   129, 130, 131, 1, 2, 1, 2, 136, 137, 138, 139, 140, 141, 142, 143, 144,
   145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160,
   161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176,
   177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192,
   193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208,
   209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224,
   225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240,
   241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256,
   257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272,
   273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 286, 285, 287, 288,
   289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 175, 176,
   175, 176, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 318, 317, 319, 320]

private def expected_coverFusionData : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16,
   17, 18, 19, 20, 20, 21, 22, 23, 24, 25, 26, 26, 27, 28, 29, 30,
   31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
   47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62,
   62, 63, 64, 65, 66, 66, 67, 68, 69, 69, 70, 71, 72, 73, 74, 75,
   76, 77, 78, 79, 80, 81, 82, 81, 82, 83, 84, 85, 86, 87, 88, 88,
   89, 90, 91, 92, 93, 93, 94, 95, 96, 96, 97, 98, 99, 100, 101, 102,
   103, 104, 105, 106, 107, 108, 107, 108, 109, 110, 111, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 125, 126, 127, 128, 128, 129,
   130, 131, 131, 132, 133, 134, 135, 136, 137, 136, 137, 138, 139, 140, 141, 142,
   143, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 152, 153, 154,
   155, 156, 157, 158, 159, 160, 161, 161, 162, 163, 164, 164, 165, 166, 167, 168,
   169, 170, 171, 172, 171, 172, 173, 174, 173, 174]

private def expected_extensionPowerTwo (c : ℕ) : ℕ := extensionPowerTwoData.getD (c - 1) 0

private def expected_extensionPowerSeven (c : ℕ) : ℕ := extensionPowerSevenData.getD (c - 1) 0

private def expected_extensionPowerSeventeen (c : ℕ) : ℕ := extensionPowerSeventeenData.getD (c - 1) 0

private def expected_coverFusion (c : ℕ) : ℕ := coverFusionData.getD (c - 1) 0

private def expected_classLabel {H : Type*} [Group H] {n : ℕ}
    (chart : ConjClasses H ≃ Fin n) (x : H) : ℕ :=
  (chart (ConjClasses.mk x)).val + 1

private def expectedMain : Prop :=
  ∀
    {B : Type} [Group B] [Finite B]
    (t : B) (ht : orderOf t = 2)
    (T : Subgroup (Subgroup.centralizer ({t} : Set B))) [T.Normal]
    (extensionChart : ConjClasses (Subgroup.centralizer ({t} : Set B)) ≃ Fin 320)
    (coverChart : ConjClasses T ≃ Fin 202)
    (z : Subgroup.center T) (hz : orderOf (z : T) = 2)
    (hzClass : classLabel coverChart (z : T) = 2)
    (hFusion : ∀ y : T,
      classLabel extensionChart (y : Subgroup.centralizer ({t} : Set B)) =
        coverFusion (classLabel coverChart y))
    (hPowerTwo : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 2) = extensionPowerTwo (classLabel extensionChart y))
    (hPowerSeven : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 7) = extensionPowerSeven (classLabel extensionChart y))
    (hPowerSeventeen : ∀ y : Subgroup.centralizer ({t} : Set B),
      classLabel extensionChart (y ^ 17) = extensionPowerSeventeen (classLabel extensionChart y))
    (x : Fin 3 → Subgroup.centralizer ({t} : Set B))
    (hClassZero : classLabel extensionChart (x 0) = 175)
    (hClassOne : classLabel extensionChart (x 1) = 291)
    (hClassTwo : classLabel extensionChart (x 2) = 303)
    (hOrderZero : orderOf (x 0) = 2)
    (hOrderOne : orderOf (x 1) = 28)
    (hOrderTwo : orderOf (x 2) = 34),
    ∀ j : Fin 3, (x j) ^ (orderOf (x j) / 2) ≠
      ((z : T) : Subgroup.centralizer ({t} : Set B))

private def expectedPowerTwo : Prop := extensionPowerTwo 291 = 116
private def expectedPowerSeven : Prop := extensionPowerSeven 116 = 5
private def expectedPowerSeventeen : Prop := extensionPowerSeventeen 303 = 175
private def expectedFusion : Prop := coverFusion 2 = 2

run_cmd do
  liftTermElabM do
    let ns := `Feit.E6TwoOriginalCOMP4HalfPowersR69
    let entries : Array (Name × Name × Bool × Nat) := #[
      (``E6TwoOriginalCOMP4HalfPowersR69.original_selected_halfpowers_ne_central, ``expectedMain, true, 24),
      (Lean.mkPrivateNameCore ns (ns ++ `powerTwo_291), ``expectedPowerTwo, true, 0),
      (Lean.mkPrivateNameCore ns (ns ++ `powerSeven_116), ``expectedPowerSeven, true, 0),
      (Lean.mkPrivateNameCore ns (ns ++ `powerSeventeen_303), ``expectedPowerSeventeen, true, 0),
      (Lean.mkPrivateNameCore ns (ns ++ `coverFusion_2), ``expectedFusion, true, 0),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerTwoData, ``expected_extensionPowerTwoData, false, 0),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerSevenData, ``expected_extensionPowerSevenData, false, 0),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerSeventeenData, ``expected_extensionPowerSeventeenData, false, 0),
      (``E6TwoOriginalCOMP4HalfPowersR69.coverFusionData, ``expected_coverFusionData, false, 0),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerTwo, ``expected_extensionPowerTwo, false, 1),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerSeven, ``expected_extensionPowerSeven, false, 1),
      (``E6TwoOriginalCOMP4HalfPowersR69.extensionPowerSeventeen, ``expected_extensionPowerSeventeen, false, 1),
      (``E6TwoOriginalCOMP4HalfPowersR69.coverFusion, ``expected_coverFusion, false, 1),
      (``E6TwoOriginalCOMP4HalfPowersR69.classLabel, ``expected_classLabel, false, 5)]
    for (target, expectedName, isTheorem, expectedDomains) in entries do
      let info ← getConstInfo target
      let some actualValue := info.value? (allowOpaque := true)
        | throwError "Missing selected TYPE/VALUE: {target}"
      if isTheorem then
        match info with
        | .thmInfo _ => pure ()
        | _ => throwError "Expected theorem: {target}"
      else
        match info with
        | .defnInfo _ => pure ()
        | _ => throwError "Expected data definition: {target}"
      let expectedInfo ← getConstInfo expectedName
      let .defnInfo expectedDef ← pure expectedInfo
        | throwError "Missing complete expected proposition/data: {target}"
      if info.isUnsafe || info.isPartial || expectedInfo.isUnsafe || expectedInfo.isPartial then
        throwError "Unsafe or partial selected declaration/expectation"
      let expectedLevels : Nat := if target == (ns ++ `classLabel) then 1 else 0
      unless info.levelParams.length == expectedLevels &&
          expectedInfo.levelParams.length == expectedLevels do
        throwError "Unexpected universe count: {target}"
      let levels := info.levelParams.map Level.param
      let expectedType := (if isTheorem then expectedDef.value else expectedDef.type).instantiateLevelParams
        expectedInfo.levelParams levels
      let expectedValue := expectedDef.value.instantiateLevelParams expectedInfo.levelParams levels
      for e in #[info.type,actualValue,expectedType,expectedValue] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean complete TYPE/VALUE/expectation: {target}"
      Meta.check info.type
      Meta.check actualValue
      Meta.check expectedType
      unless ← isDefEq info.type expectedType do
        throwError "Whole expected TYPE mismatch: {target}"
      unless ← isDefEq (← inferType actualValue) info.type do
        throwError "Stored VALUE has different TYPE: {target}"
      unless isTheorem do
        Meta.check expectedValue
        unless ← isDefEq actualValue expectedValue do
          throwError "Full fixed data VALUE differs from expected literal definition: {target}"
      for e in #[(← instantiateMVars info.type), (← instantiateMVars actualValue),
          (← instantiateMVars expectedType), (← instantiateMVars expectedValue)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-comparison expression: {target}"
      let axioms ← Lean.collectAxioms target
      for axiomName in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
          throwError "Unexpected selected axiom: {target}: {axiomName}"
      logInfo m!"FEIT_SELECTED_KIND {target}: theorem={isTheorem}; unsafe={info.isUnsafe}; partial={info.isPartial}; levels={info.levelParams}"
      logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={actualValue.hasSorry} valueSynthetic={actualValue.hasSyntheticSorry} valueMVar={actualValue.hasMVar} valueFVar={actualValue.hasFVar} valueLoose={actualValue.hasLooseBVars}"
      logInfo m!"FEIT_AXIOMS {target}: {axioms}"
      for (label,e) in #[("TYPE",info.type),("BODY",actualValue),("EXPECTED_TYPE",expectedType)] do
        let rendered := (← ppExpr e).pretty
        logInfo m!"FEIT_SELECTED_{label} {target}: {rendered}"
        logInfo m!"FEIT_DISPLAY {target} {label}: chars={rendered.length}; hasEllipsis={rendered.contains '⋯'}"
      unless isTheorem do
        logInfo m!"FEIT_EXPECTED_DATA {target}: {expectedValue}"
      forallTelescope info.type fun xs result => do
        unless xs.size == expectedDomains do
          throwError "Unexpected complete forall domain count: {target}: {xs.size}"
        for (x,i) in xs.toList.zipIdx do
          let d ← getFVarLocalDecl x
          logInfo m!"FEIT_DOMAIN {target} {i} {d.userName}: {d.type}"
          if isTheorem then
            if ← isDefEq d.type result then
              throwError "Theorem takes its conclusion directly: {target}"
        logInfo m!"FEIT_RESULT {target}: {result}"
      logInfo m!"FEIT_COMPLETE_CONTRACT_PASS {target}: domains={expectedDomains}; wholeDataValueChecked={!isTheorem}"

end Feit.Resume69E6TwoOriginalCOMP4HalfPowersOwnR69

feit_assert_module_axioms Feit.E6TwoOriginalCOMP4HalfPowersR69

run_cmd do
  liftTermElabM do
    let env ← getEnv
    let moduleName := `Feit.E6TwoOriginalCOMP4HalfPowersR69
    let some moduleIndex := env.getModuleIdx? moduleName
      | throwError "Missing exact COMP4 mathematical module"
    let some moduleData := env.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing complete module inventory"
    unless moduleData.constNames.size ≥ 14 do
      throwError "Module inventory lacks the fourteen authored values"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      if info.isUnsafe || info.isPartial then
        throwError "Unsafe or partial inventory declaration: {declaration}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Valueless declaration in this theorem/definition-only module: {declaration}"
      let kind ← match info with
        | .thmInfo _ => pure "theorem"
        | .defnInfo _ => pure "definition"
        | _ => throwError "Unexpected inventory declaration kind: {declaration}"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean inventory TYPE/VALUE: {declaration}"
      Meta.check info.type
      Meta.check value
      unless ← isDefEq (← inferType value) info.type do
        throwError "Inventory VALUE has different TYPE: {declaration}"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      logInfo m!"FEIT_INVENTORY_FLAGS {declaration}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
      logInfo m!"FEIT_INVENTORY_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_INVENTORY_BODY {declaration}: {value}"
    logInfo m!"FEIT_INVENTORY_COMPLETE {moduleName}: {moduleData.constNames.size}"
