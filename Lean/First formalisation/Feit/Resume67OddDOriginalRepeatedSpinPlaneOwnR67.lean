import Feit.AxiomGate
import Feit.OddDOriginalRepeatedSpinPlaneR67

/-! Strict audit of the SAME selected Spin plane and pair component inclusion.
All original geometric/Clifford dictionaries remain explicit. Exact main
input/result comparisons supplement raw provider occurrence checks. All stored
module values, including private/generated helpers, remain mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalRepeatedSpinPlaneR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one
#print Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root
#print Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes
#print Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component
feit_report_type Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component
#print Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component
#print Feit.OddDOriginalRepeatedSpinPlaneR67.spinCoordinates
#print Feit.OddDOriginalRepeatedSpinPlaneR67.centralCoordinate
#print Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates
#print Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinatesHom
#print Feit.OddDOriginalRepeatedSpinPlaneR67.HyperbolicFrameConditions
#print Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput
#print Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus
#print Feit.OddDOriginalRepeatedSpinPlaneR67.outsideSelected
#print Feit.OddDOriginalRepeatedSpinPlaneR67.originalSpinPlane
#print Feit.OddDOriginalRepeatedSpinPlaneR67.originalPairSpin
#print Feit.OddDOriginalRepeatedSpinPlaneR67.originalSpinPlaneInPair

run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component,
      `Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
          for hypothesis in hypotheses do
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {← inferType hypothesis}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

run_cmd do
  for (structureName,fields) in #[
    (`Feit.OddDOriginalRepeatedSpinPlaneR67.HyperbolicFrameConditions,
      #[`symmetric,`nonsingular,`positive_isotropic,`negative_isotropic,`dual_columns,`complement]),
    (`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput,
      #[`positive_action,`negative_action,`complement_action,`scalar_coordinate,`natural_kernel]),
    (`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus,
      #[`regular_comp,`regular_restrict,`connected_le_component])
  ] do
    let some structureInfo := Lean.getStructureInfo? (← getEnv) structureName
      | throwError "Missing exact original Spin structure {structureName}"
    unless structureInfo.fieldNames.size == fields.size do
      throwError "Unexpected original Spin field inventory {structureName}"
    let constructor ← getConstInfo (structureName ++ `mk)
    logInfo m!"FEIT_SPIN_STRUCTURE_CONSTRUCTOR {structureName}: {constructor.type}"
    for i in [:fields.size] do
      let some field := structureInfo.getProjFn? i
        | throwError "Missing original Spin projection {structureName} index{i}"
      unless field == structureName ++ fields[i]! do
        throwError "Unexpected original Spin field {field}"
      let info ← getConstInfo field
      logInfo m!"FEIT_SPIN_STRUCTURE_FIELD {field}: {info.type}"
    logInfo m!"FEIT_SPIN_STRUCTURE_PASS {structureName}: fields={fields}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component
    let info ← getConstInfo target
    let required : Array Name := #[`K,`s,`t,`lengths,`J,`X,`B,`reduce,`embed,`L,`a,`C,`hC,
      `frame,`Spin,`pi,`z0,`h2,`frameEvidence,`chart,`H,`uSO,`hu,`hX,`uSpin,`hupi,
      `gammaSpin,`hgamma,`A,`R,`imageLaws,`calculus,`unitGeometry,`coordinateGeometry,
      `spinGeometry,`pairGeometry,`unitModel,`pairModel,`coordinateRegular,`chartRegular,`hodd]
    let forbidden : Array Name := #[`hcomponent,`hZ0Component,`hPairConnected,`hLambda,
      `hLift,`hProjection,`hOrbit,`hStabilizer,`hcharacter,`hfield,`hOutcome,`hFull,`hFinal]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some p := xs.find? (fun p => p.1 == n) | throwError "Missing SAME Spin input {n}"
      return p.2
    let has (e : Expr) (n : Name) : Bool := (Expr.find? (fun t => t.isConstOf n) e).isSome
    let mentions (e x : Expr) : Bool := (Expr.find? (fun t => t == x) e).isSome
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) : MetaM Nat := do
      match fuel with
      | 0 => throwError "Original Spin telescope exceeded128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Unexpected supplied original Spin outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_SPIN_INPUT {n}: {t}"
            return (← visit fuel (body.instantiate1 x) (xs.push (n,x))) + 1
        | .letE .. => throwError "Unexpected outer let in original Spin theorem"
        | .mdata _ body => visit fuel body xs
        | _ =>
          for n in required do
            unless (xs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected exactly one SAME Spin input {n}"
          let K ← get xs `K
          let s ← get xs `s
          let lengths ← get xs `lengths
          let J ← get xs `J
          let X ← get xs `X
          let B ← get xs `B
          let reduce ← get xs `reduce
          let embed ← get xs `embed
          let L ← get xs `L
          let a ← get xs `a
          let C ← get xs `C
          let hC ← get xs `hC
          let frame ← get xs `frame
          let Spin ← get xs `Spin
          let pi ← get xs `pi
          let z0 ← get xs `z0
          let h2 ← get xs `h2
          let frameEvidence ← get xs `frameEvidence
          let chart ← get xs `chart
          let H ← get xs `H
          let uSO ← get xs `uSO
          let uSpin ← get xs `uSpin
          let hupi ← get xs `hupi
          let gammaSpin ← get xs `gammaSpin
          let hgamma ← get xs `hgamma
          let A ← get xs `A
          let unitGeometry ← get xs `unitGeometry
          let coordinateGeometry ← get xs `coordinateGeometry
          let spinGeometry ← get xs `spinGeometry
          let pairGeometry ← get xs `pairGeometry
          let pairModel ← get xs `pairModel
          let coordinateRegular ← get xs `coordinateRegular
          let chartRegular ← get xs `chartRegular
          let hodd ← get xs `hodd
          let naturalInput ← mkAppM
            ``Feit.OddDOriginalRepeatedNaturalAttachmentR67.PublishedNaturalTensorInput
            #[lengths,J,X,B,reduce,embed]
          unless ← isDefEq (← inferType L) naturalInput do
            throwError "L is not the SAME original natural tensor dictionary"
          let expectedFrame ← mkAppM
            ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame #[lengths,a,C]
          unless ← isDefEq (← inferType frame) expectedFrame do
            throwError "frame is not the literal selected tensor basis"
          let twoS ← mkAppM ``Nat.mul #[mkNatLit 2,s]
          let leftIndex ← mkAppM ``Fin #[twoS]
          let selected ← mkAppOptM ``Sum.inr #[some leftIndex,some (← inferType a),some a]
          let d := mkApp lengths selected
          unless ← isDefEq (← inferType hodd) (← mkAppM ``Odd #[d]) do
            throwError "Odd length does not concern the SAME selected multiplicity-two block"
          let finD ← mkAppM ``Fin #[d]
          let finTwo ← mkAppM ``Fin #[mkNatLit 2]
          let zeroFin ← mkAppOptM ``OfNat.ofNat #[some finTwo,some (mkNatLit 0),none]
          let oneFin ← mkAppOptM ``OfNat.ofNat #[some finTwo,some (mkNatLit 1),none]
          let positive ← mkAppM
            ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.positive #[frame]
          let negative ← mkAppM
            ``Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame.negative #[frame]
          let plus ← withLocalDeclD `j finD fun j => do
            let col ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn
              #[lengths,a,C,mkApp positive j,zeroFin]
            mkLambdaFVars #[j] col
          let minus ← withLocalDeclD `j finD fun j => do
            let col ← mkAppM ``Feit.OddDOriginalRepeatedPlaneActionR67.tensorColumn
              #[lengths,a,C,mkApp negative j,oneFin]
            mkLambdaFVars #[j] col
          let perp ← mkAppOptM ``Feit.OddDOriginalRepeatedSpinPlaneR67.outsideSelected
            #[some K,none,none,none,some lengths,some a]
          let expectedEvidence ← mkAppM
            ``Feit.OddDOriginalRepeatedSpinPlaneR67.HyperbolicFrameConditions #[J,d,plus,minus,perp]
          unless ← isDefEq (← inferType frameEvidence) expectedEvidence do
            throwError "Polar frame evidence is not the actual selected columns/complement"
          let expectedChart ← mkAppM
            ``Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput
            #[J,h2,pi,z0,d,plus,minus,perp,frameEvidence,chart]
          unless ← isDefEq (← inferType H) expectedChart do
            throwError "Uniform chart is not bound to SAME field/frame/pi/z0/coordinates"
          let gramType ← inferType hC
          unless gramType.getAppFn.isConstOf ``Eq && mentions gramType B &&
              mentions gramType a && mentions gramType C && has gramType ``Matrix.transpose &&
              has gramType ``Feit.OddDOriginalRepeatedPairTensorR67.hyperbolicPlane do
            throwError "Missing actual selected Gram equality"
          let piu ← mkAppM ``DFunLike.coe #[pi,uSpin]
          let piuMatrix ← mkAppM ``Units.val #[piu]
          let uOrth ← mkAppM ``Subtype.val #[uSO]
          let uUnit ← mkAppM ``Subtype.val #[uOrth]
          let uMatrix ← mkAppM ``Units.val #[uUnit]
          unless ← isDefEq (← inferType hupi) (← mkEq piuMatrix uMatrix) do
            throwError "Unipotent lift square is not SAME pi/uSpin/uSO"
          forallTelescope (← inferType hgamma) fun rs result => do
            unless rs.size == 1 do throwError "Gamma natural square has extra parameters"
            let g ← mkAppM ``DFunLike.coe #[gammaSpin,rs[0]!]
            let pg ← mkAppM ``DFunLike.coe #[pi,g]
            let mat ← mkAppM ``Units.val #[pg]
            let centered ← mkAppM ``Feit.OddDOriginalRepeatedPairTensorR67.centeredGamma
              #[lengths,rs[0]!]
            unless ← isDefEq result (← mkEq mat centered) do
              throwError "Gamma square is not literal centeredGamma at SAME parameter"
            logInfo m!"FEIT_SPIN_GAMMA_SQUARE {result}"
          let pair ← mkAppM ``Feit.OddDOriginalRepeatedSpinPlaneR67.originalPairSpin
            #[Spin,uSpin,gammaSpin]
          let expectedModel ← mkAppM
            ``Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.SubgroupModel
            #[A,spinGeometry,pair,pairGeometry]
          unless ← isDefEq (← inferType pairModel) expectedModel do
            throwError "Pair geometry is not the induced SAME literal pair subgroup"
          let coordinateMap ← mkAppOptM
            ``Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinatesHom #[some K,none,some d]
          let expectedCoordinateRegular ← mkAppM
            ``Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.Regular
            #[A,unitGeometry,coordinateGeometry,coordinateMap]
          let expectedChartRegular ← mkAppM
            ``Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.Regular
            #[A,coordinateGeometry,spinGeometry,chart]
          unless (← isDefEq (← inferType coordinateRegular) expectedCoordinateRegular) &&
              (← isDefEq (← inferType chartRegular) expectedChartRegular) do
            throwError "Regularity inputs do not use SAME standard coordinates and ambient chart"
          let component ← mkAppM
            ``Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage.component
            #[A,pairGeometry]
          let subtype ← mkAppM ``Subgroup.subtype #[pair]
          let mapped ← mkAppM ``Subgroup.map #[subtype,component]
          let expectedConclusion ← mkAppM ``Membership.mem #[mapped,z0]
          unless ← isDefEq e expectedConclusion do
            throwError "Conclusion is not actual z0 in SAME literal pair identity component"
          logInfo m!"FEIT_SPIN_NATURAL_INPUT {naturalInput}"
          logInfo m!"FEIT_SPIN_FRAME {expectedFrame}"
          logInfo m!"FEIT_SPIN_FRAME_EVIDENCE {expectedEvidence}"
          logInfo m!"FEIT_SPIN_CHART {expectedChart}"
          logInfo m!"FEIT_SPIN_GRAM {gramType}"
          logInfo m!"FEIT_SPIN_PAIR_MODEL {expectedModel}"
          logInfo m!"FEIT_SPIN_COORDINATE_REGULAR {expectedCoordinateRegular}"
          logInfo m!"FEIT_SPIN_CHART_REGULAR {expectedChartRegular}"
          logInfo m!"FEIT_STORED_SPIN_CONCLUSION {e}"
          return 0
    let count ← visit 128 info.type #[]
    unless count == 44 do throwError "Expected44 actual Spin inputs, got{count}"
    logInfo m!"FEIT_STORED_SPIN_INPUT_PASS {target}: forall={count}; required={required.size}; outerLets=0"

run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) (auxiliaryPrefix : Name := .anonymous) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut expandedHelpers : Array Name := #[]
      let environment ← getEnv
      let some moduleIndex := environment.getModuleIdx? `Feit.OddDOriginalRepeatedSpinPlaneR67
        | throwError "Missing exact generated-helper module"
      let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
        | throwError "Missing exact generated-helper module data"
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw scan exceeded65536 distinct nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
            if auxiliaryPrefix != .anonymous && n != auxiliaryPrefix && auxiliaryPrefix.isPrefixOf n then
              unless expandedHelpers.contains n do
                if expandedHelpers.size >= 128 then
                  throwError "Generated-helper scan exceeded128 names at {label}"
                unless moduleData.constNames.contains n do
                  throwError "Generated helper is outside exact target module: {n}"
                let helper ← getConstInfo n
                let some helperValue := helper.value? (allowOpaque := true)
                  | throwError "Missing stored generated-helper value {n}"
                unless !helper.type.hasSorry && !helper.type.hasSyntheticSorry &&
                    !helper.type.hasMVar && !helper.type.hasFVar &&
                    !helperValue.hasSorry && !helperValue.hasSyntheticSorry &&
                    !helperValue.hasMVar && !helperValue.hasFVar do
                  throwError "Generated helper contains a placeholder: {n}"
                expandedHelpers := expandedHelpers.push n
                pending := helperValue :: pending
                logInfo m!"FEIT_RAW_GENERATED_HELPER_VALUE {label}: {n}: {helperValue}"
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj n i body =>
            if #[`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput, `Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus, `Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws, `Feit.OddDOriginalRepeatedIdentityComponentR67.AlgebraicComponentLanguage, `Feit.OddDOriginalRepeatedPlaneActionR67.SelectedTensorFrame].contains n then
              let some structureInfo := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact central-cover input structure metadata {n}"
              let some projection := structureInfo.getProjFn? i
                | throwError "Missing exact central-cover input projection {n} index{i}"
              if !found.contains projection then found := found.push projection
              logInfo m!"FEIT_RAW_INPUT_PROJECTION {label}: {n} index={i} name={projection}"
            pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_GENERATED_HELPERS {label}: {expandedHelpers}"
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    for (target,required) in #[
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_z0_mem_pair_component, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component,`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_pair_component, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus.regular_comp,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus.regular_restrict,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedComponentImageCalculus.connected_le_component,`Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws.image_connected,`Feit.OddDOriginalRepeatedRegularComponentR67.PublishedConnectedImageLaws.gm_connected]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.originalSpinPlaneInPair, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_mem_pair, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent,`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_unipotent, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.natural_kernel,`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection,`Feit.OddDOriginalRepeatedProjectiveCentralizerR67.commutes_cayley_iff]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_commutes_gamma, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.natural_kernel,`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection,`Feit.OddDOriginalRepeatedPairTensorR67.onePlanePairHom]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_projection, #[`Feit.OddDOriginalRepeatedPlaneActionR67.original_plane_matrix_from_columns,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.positive_action,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.negative_action,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.complement_action]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.original_spin_plane_negative_one, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinates_negative_one,`Feit.OddDOriginalRepeatedSpinPlaneR67.PublishedHyperbolicChartInput.scalar_coordinate]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.square_parameter_commutes, #[`Feit.OddDOriginalRepeatedSpinPlaneR67.units_have_square_root,`commutatorElement_mul_left_eq_conj_mul,`commutatorElement_eq_one_iff_commute]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.originalSpinPlane, #[`MonoidHom.comp,`Feit.OddDOriginalRepeatedSpinPlaneR67.repeatedCoordinatesHom]),
      (`Feit.OddDOriginalRepeatedSpinPlaneR67.originalPairSpin, #[`Subgroup.centralizer,`Set.range])
    ] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing original Spin provider body {target}"
      let found ← constants s!"{target}:VALUE" value target
      for n in required do
        unless found.contains n do throwError "Missing actual Spin provider {n} in {target}"
      logInfo m!"FEIT_SPIN_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalRepeatedSpinPlaneR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throwError "Missing mandatory stored value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "intrinsic_inductive"
      | .ctorInfo _ => "intrinsic_constructor"
      | .recInfo _ => "intrinsic_recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
