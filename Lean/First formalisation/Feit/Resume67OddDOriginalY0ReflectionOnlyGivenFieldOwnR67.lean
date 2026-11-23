import Feit.AxiomGate
import Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67

/-! Strict audit of the SAME GIVEN y0 field caller using only its rational
reflection. The three alternate-inverter inputs are forbidden in the stored
telescope; auxiliary obligations are derived, with full mandatory inventory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le
feit_report_type Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le
#print Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67.original_y0_reflection_only_given_field_le] do
      let info ← getConstInfo declaration
      let proposition ← isProp info.type
      logInfo m!"FEIT_DECLARATION_KIND {declaration} isProp={proposition}"
      unless proposition do
        throwError "Expected proposition-valued theorem {declaration}"
      let required : Array Name := #[`G, `Classes, `D, `A, `N, `chi, `z0, `omega, `hz02, `hz0ne, `F, `sDual, `pDual, `hLang, `k, `reflection, `cParam, `hk2, `hs4, `hs2, `hCentreWords, `HCharge, `zDualCharge, `hzDualCharge, `TCharge, `scalarFCharge, `xCharge, `pairCharge, `nCharge, `coordIndex, `hCoordZeroCharge, `hCoordOmegaCharge, `hDualityCharge, `Dtilde, `Ftilde, `q, `hfixedLift, `hkernelCentral, `sTilde, `hqs, `hFsTilde, `R, `hR, `hcommon, `T, `hsT, `hkernelT, `isMaxSplit, `hT, `hTtransport, `hGM, `LabelO, `LabelJ, `HO, `HJ, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `graph, `graphGroup, `hGraph, `dual, `hDual, `cusp, `staircase, `hCuspGraph, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO, `hCoefficientJ, `hCoefficientTuple, `transport, `hTransport, `lineEquiv, `character, `hG, `hN, `hcomplex, `hSV, `hConjugation, `hCentral, `rho, `hrho, `rClass, `hr, `rankS, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `factorsG, `factorsH, `c1, `c2, `num, `den, `hookA, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `hUN, `hchi, `p, `Fq, `psi, `hpsi, `dim, `pi, `X, `hTrace, `KCharge, `ACharge, `fCharge, `zetaCharge, `hPrimitiveCharge, `hOddCharge, `cliffCharge, `hFaithfulCharge, `hScalarCharge, `bCharge, `uPlusCharge, `uZeroCharge, `hLiftCharge, `hPlusSquareCharge, `hZeroSquareCharge, `hPlusZeroCharge, `PhiCharge, `hIntertwineCharge, `hCoefficientsCharge, `hFPlusCharge, `hFZeroCharge, `tailCharge, `hLiteralTCharge, `hPlusTailCharge, `hZeroTailCharge, `hFTailCharge, `ECharge, `JCharge, `planeFactorsCharge, `hLiteralFactorsCharge, `hPlusECharge, `hZeroECharge, `hPlusJCharge, `hZeroJCharge, `hFECharge, `hFJCharge, `piSCCharge, `hPiScalarCharge, `FqBarCharge, `hCoverSquareCharge, `hProjectionCharge, `hActualFCharge, `MCharge, `firstCharge, `hZeroMCharge, `hMWordCharge, `hMSquareCharge, `hESquareCharge, `hJSquareCharge, `hMMCharge, `hEECharge, `hJJCharge, `hEJCharge, `hMECharge, `hMJCharge, `hPlusMCharge, `bPrimeCharge, `hPrimeCharge, `hReflectionCharge]
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name) := do
        match fuel with
        | 0 => throwError "Stored original telescope exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`gDual, `hgcentral, `hcomponentGR, `hAuxiliaryCentral, `hAuxiliaryComponent, `hinverts, `hcomponentR, `hInvertsDerived, `hComponentRDerived, `hReflectionFixed, `hInverter, `hFs, `hFsDerived, `hFixed, `hProjected, `hKProduct, `hQProduct, `hFx, `factorsCharge, `componentCharge, `ell2Charge, `aCharge, `rCharge, `hFixCharge, `hTCharge, `hFactorsCharge, `hScalarTCharge, `hScalarFactorsCharge,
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
      let found ← visit 256 info.type
      for n in required do
        unless (found.filter (· == n)).size == 1 do
          throwError "Expected exactly one original input {n}"
      unless found.size == 218 do
        throwError "Expected exactly218 original/Clifford/reflection binder domains"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {declaration}: {found.size} forall binders; {required.size} original names; no outer context lets"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0ReflectionOnlyGivenFieldR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
