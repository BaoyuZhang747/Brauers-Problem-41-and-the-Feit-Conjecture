import Feit.AxiomGate
import Feit.OddDOriginalY0NaturalCoverPairingR67

/-! Strict audit of the actual natural-cover/finite-charge y0 field caller.
The selected coordinate equations are derived. The full primitive constructor
and every generated declaration are audited. Only the exact kernel inductive,
constructor and recursor may lack values; their full types are checked.
Literal outcome-name controls supplement independent semantic source review. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0NaturalCoverPairingR67.coordinateVector,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.rootLattice,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.doubledWeights,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.centralCoboundary,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.chargeQuotient,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.chargeMap,
      `Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0NaturalCoverPairingR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le
#print Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le

feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.coordinateVector
#print Feit.OddDOriginalY0NaturalCoverPairingR67.coordinateVector
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.rootLattice
#print Feit.OddDOriginalY0NaturalCoverPairingR67.rootLattice
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.doubledWeights
#print Feit.OddDOriginalY0NaturalCoverPairingR67.doubledWeights
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.centralCoboundary
#print Feit.OddDOriginalY0NaturalCoverPairingR67.centralCoboundary
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.chargeQuotient
#print Feit.OddDOriginalY0NaturalCoverPairingR67.chargeQuotient
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.chargeMap
#print Feit.OddDOriginalY0NaturalCoverPairingR67.chargeMap
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput
feit_report_type Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput.mk
#print Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput.mk

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued theorem {declaration}"
      let required : Array Name := #[`G, `Classes, `D, `A, `N, `chi, `z0, `omega, `hz02, `hz0ne, `F, `sDual, `pDual, `hLang, `k, `reflection, `cParam, `hk2, `hs4, `hs2, `hCentreWords, `p, `rankS, `KCharge, `fCharge, `zetaCharge, `hPrimitiveCharge, `hOddCharge, `ACharge, `HCharge, `cliffCharge, `hFaithfulCharge, `zDualCharge, `hzDualCharge, `hScalarCharge, `bCharge, `uPlusCharge, `uZeroCharge, `hLiftCharge, `hPlusSquareCharge, `hZeroSquareCharge, `hPlusZeroCharge, `scalarFCharge, `PhiCharge, `hIntertwineCharge, `hCoefficientsCharge, `hFPlusCharge, `hFZeroCharge, `TCharge, `tailCharge, `hLiteralTCharge, `hPlusTailCharge, `hZeroTailCharge, `hFTailCharge, `ECharge, `JCharge, `planeFactorsCharge, `hLiteralFactorsCharge, `hPlusECharge, `hZeroECharge, `hPlusJCharge, `hZeroJCharge, `hFECharge, `hFJCharge, `xCharge, `piSCCharge, `hPiScalarCharge, `FqBarCharge, `hCoverSquareCharge, `hProjectionCharge, `hActualFCharge, `MCharge, `firstCharge, `hZeroMCharge, `hMWordCharge, `hMSquareCharge, `hESquareCharge, `hJSquareCharge, `hMMCharge, `hEECharge, `hJJCharge, `hEJCharge, `hMECharge, `hMJCharge, `hPlusMCharge, `bPrimeCharge, `hPrimeCharge, `hReflectionCharge, `pairCharge, `hDualityCharge, `Dtilde, `Ftilde, `q, `hfixedLift, `hkernelCentral, `sTilde, `hqs, `hFsTilde, `R, `hR, `hcommon, `T, `hsT, `hkernelT, `isMaxSplit, `hT, `hTtransport, `hGM, `LabelO, `LabelJ, `HO, `HJ, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `graph, `graphGroup, `hGraph, `dual, `hDual, `cusp, `staircase, `hCuspGraph, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO, `hCoefficientJ, `hCoefficientTuple, `transport, `hTransport, `lineEquiv, `character, `hG, `hN, `hcomplex, `hSV, `hConjugation, `hCentral, `rho, `hrho, `rClass, `hr, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `factorsG, `factorsH, `c1, `c2, `num, `den, `hookA, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `hUN, `hchi, `Fq, `psi, `hpsi, `dim, `pi, `X, `hTrace, `VDual, `VPrimal, `QDual, `QPrimal, `BDual, `BPrimal, `SODual, `SOPrimal, `dualCover, `toOriginalDual, `hNaturalDualSquare, `HPrimal, `APrimal, `cliffPrimal, `hCliffPrimal, `primalCover, `iN, `hInjectiveN, `FPrimal, `hFixedPointsN, `iNZ, `hCentreInclusion, `hPrimalScalar, `EPrimal, `hPrimalUnit, `hPrimalOrthogonal, `volumeCoeff, `hPrimalVolume, `scalarInclusion, `BTrace, `hNaturalTrace, `FZCharge, `hCentralFrobenius, `rootFDual, `rootFPrimal, `hRootFDual, `hRootFPrimal, `hRootFAdjoint, `finitePair, `hPairDescent, `hCanonicalPairing]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 512-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`nCharge, `coordIndex, `hCoordZeroCharge, `hCoordOmegaCharge, `hImageOmega, `hImageScalar, `hScalarNontrivial, `hCoords, `gDual, `hgcentral, `hcomponentGR, `hAuxiliaryCentral, `hAuxiliaryComponent, `hinverts, `hcomponentR, `hInvertsDerived, `hComponentRDerived, `hReflectionFixed, `hInverter, `hFs, `hFsDerived, `hFixed, `hProjected, `hKProduct, `hQProduct, `hFx, `factorsCharge, `componentCharge, `ell2Charge, `aCharge, `rCharge, `hFixCharge, `hTCharge, `hFactorsCharge, `hScalarTCharge, `hScalarFactorsCharge,
                `chargeU, `hchargeZero, `hchargeOmega, `hObstruction,
                `hline, `hpositive, `hpacket, `hTwist, `hfield, `hthetaK,
                `hThetaField, `hanchorK, `hanchorField, `hseparate, `hcover, `hmatched,
                `cl, `gPair, `U0, `theta0, `Ug, `thetag, `anchor].contains n then
              throwError "Unexpected supplied line/field/packet outcome {n}"
            withLocalDecl n bi t fun x => do
              logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
              if required.contains n then
                logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
              let found ← visit fuel (body.instantiate1 x)
              return found.push n
          | .letE n _ _ _ _ =>
            throwError "Unexpected outer context let {n}"
          | .mdata _ body => visit fuel body
          | _ =>
            logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
            unless e.getAppFn'.isConstOf ``LE.le &&
                (Expr.find? (fun t => t.isConstOf ``Feit.Irr.field) e).isSome &&
                (Expr.find? (fun t => t.isConstOf ``Feit.cyclotomicField) e).isSome do
              throwError "Expected original chi field <= CFp conclusion"
            return #[]
      let found ← visit 512 info.type
      for n in required do
        unless (found.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      unless found.size == 264 do
        throwError "Expected exactly264 original/natural-cover/finite-charge binder domains"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {found.size} forall binders; {required.size} original names; no outer context lets"


-- Full constructor domains, including the genuine uniform full-frame rule.
run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput.mk
    let info ← getConstInfo declaration
    let fields : Array Name := #[`hyperbolic, `orthogonal_carrier, `iota,
      `iota_injective, `vector_square, `natural, `vector_action, `torus,
      `torus_left, `torus_right, `centreEval, `centre_surjective,
      `centre_kernel, `cover_square, `full_frame_rule]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
      match fuel with
      | 0 => throwError "Primitive constructor exceeds96 domains"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_PRIMITIVE_CONSTRUCTOR_BINDER {n}: {t}"
            let found ← visit fuel (body.instantiate1 x)
            return found.push n
        | .mdata _ body => visit fuel body
        | .letE n _ _ _ _ => throwError "Unexpected primitive constructor let {n}"
        | _ =>
          unless e.getAppFn'.isConstOf ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput do
            throwError "Unexpected primitive constructor result"
          logInfo m!"FEIT_PRIMITIVE_CONSTRUCTOR_RESULT {e}"
          return #[]
    let found ← visit 96 info.type
    for n in fields do
      unless (found.filter (· == n)).size == 1 do
        throwError "Expected exactly one uniform primitive field {n}"
    unless found.size == 31 do
      throwError "Expected31 primitive constructor parameters/fields"
    logInfo m!"FEIT_PRIMITIVE_CONSTRUCTOR_PASS {found.size} domains; {fields.size} actual structural fields"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0NaturalCoverPairingR67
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
      let allowed := match info with
        | .inductInfo _ => declaration == ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput
        | .ctorInfo _ => declaration == ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput.mk
        | .recInfo _ => declaration == ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput.rec
        | _ => false
      unless allowed do
        throwError "Unexpected valueless inventory declaration {declaration}"
      logInfo m!"FEIT_KERNEL_TYPE_ONLY {declaration}: {info.type}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
