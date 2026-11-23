import Feit.AxiomGate
import Feit.OddDOriginalY1ExceptionalVolumePacketR67

/-! Strict audit of the original odd-c, tau=0 exceptional volume packet join.
All selected/module type and value placeholder/metavariable/free-variable
checks remain mandatory. The exact SAME chi/rho/N/sigma result is reconstructed
after the full nonreducing telescope. Name controls are literal structural
checks, not a semantic detector of outcome assumptions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.OddDOriginalY1ExceptionalVolumePacketR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet
feit_report_type Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet
#print Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY1ExceptionalVolumePacketR67.original_exceptional_volume_packet
    let info ← getConstInfo declaration
    unless ← isProp info.type do throwError "Expected full-kappa packet theorem"
    let required : Array Name := #[`K, `VD, `VP, `CD, `CP, `HD, `HP, `D, `Dtilde, `G, `HO, `HJ, `O, `J, `p, `f, `s, `c, `x, `hs, `hc, `hCuspidal, `ζ, `hζ, `hq, `first, `QD, `QP, `BD, `BP, `SOD, `SOP, `cliffD, `cliffP, `hCliffD, `hCliffP, `ID, `IP, `B, `hQdiagonal, `reflection, `hReflection, `hEvenWord, `b, `bPrime, `T, `R, `hB, `hPrime, `hT, `hFactor, `sigmaScalar, `hSigma, `sigmaV, `hSigmaB, `FqNat, `F0Nat, `FNat, `FH, `hFqNat, `hSpinNatural, `tNat, `hS, `hSPlus, `hSMinus, `hSE, `hSJ, `hF0, `hF, `piNat, `piSC, `hNaturalDualSquare, `hKernelCentral, `hPiMinus, `F, `hSpinDual, `sDual, `hParameter, `N, `chi, `z0, `omega, `hz02, `hz0ne, `iN, `hInjectiveN, `FPrimal, `hFixedPointsN, `iNZ, `hCentreInclusion, `E, `hEUnit, `hEOrthogonal, `volumeCoeff, `hVolume, `FZ, `hCentralFrobenius, `rootFDual, `rootFPrimal, `hRootFDual, `hRootFPrimal, `hRootFAdjoint, `finitePair, `pair, `hDescent, `hCanonical, `hDuality, `Ftilde, `q, `hqF, `sTilde, `hqs, `hFsTilde, `Rfixed, `hRfixed, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `cusp, `staircase, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `hCoefficientO, `hCoefficientJ, `lineEquiv, `character, `hG, `hN, `hcomplex, `hSV, `hCentral, `rho, `hrho, `hchi, `sigma, `hfix]
    let contexts : Array Name := #[]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n)
        | throwError "Missing SAME-object input {n}"
      return pair.2
    let checkResult (e : Expr) (xs : Array (Name × Expr)) : MetaM Unit := do
      let actualG ← get xs `G
      let actualN ← get xs `N
      let actualChi ← get xs `chi
      let actualRho ← get xs `rho
      let actualHG ← get xs `hG
      let actualHN ← get xs `hN
      let actualSigma ← get xs `sigma
      let actualHChi ← get xs `hchi
      let actualS ← get xs `s
      let actualK ← get xs `K
      let actualV ← get xs `VD
      let actualB ← get xs `B
      let basisType ← inferType actualB
      unless basisType.getAppFn'.isConstOf ``Module.Basis do
        throwError "Original basis is not a Module.Basis"
      let basisArgs := basisType.getAppArgs
      unless basisArgs.size >= 3 do throwError "Missing original basis domains"
      let actualC ← get xs `c
      let zeroIndex ← mkAppM ``Feit.OddDOriginalY1NaturalInverterR67.Index
        #[actualS, actualC]
      unless (← isDefEq basisArgs[0]! zeroIndex) &&
          (← isDefEq basisArgs[1]! actualK) && (← isDefEq basisArgs[2]! actualV) do
        throwError "Basis does not have the SAME literal exceptional-plane carrier"
      let actualPi ← get xs `piNat
      let actualTNat ← get xs `tNat
      let actualSDual ← get xs `sDual
      let actualParameter ← get xs `hParameter
      let piValue ← mkAppM ``DFunLike.coe #[actualPi, actualTNat]
      unless ← isDefEq (← inferType actualParameter) (← mkEq piValue actualSDual) do
        throwError "Natural projection does not identify the SAME dual parameter"
      let actualQ ← get xs `q
      let actualSTilde ← get xs `sTilde
      let actualHqs ← get xs `hqs
      let qValue ← mkAppM ``DFunLike.coe #[actualQ, actualSTilde]
      unless ← isDefEq (← inferType actualHqs) (← mkEq qValue actualSDual) do
        throwError "Selected regular lift does not lie over the SAME dual parameter"
      let actualFTilde ← get xs `Ftilde
      let actualHFsTilde ← get xs `hFsTilde
      let fValue ← mkAppM ``DFunLike.coe #[actualFTilde, actualSTilde]
      unless ← isDefEq (← inferType actualHFsTilde) (← mkEq fValue actualSTilde) do
        throwError "Frobenius fixedness changed the actual selected lift"
      let sSquared ← mkAppM ``HPow.hPow #[actualS, mkNatLit 2]
      let twiceS ← mkAppM ``Nat.mul #[mkNatLit 2, sSquared]
      let rank ← mkAppM ``Nat.add #[twiceS, actualC]
      for tuple in #[(`ID, `QD, `BD, `SOD, `cliffD), (`IP, `QP, `BP, `SOP, `cliffP)] do
        let input ← get xs tuple.1
        let quadratic ← get xs tuple.2.1
        let basis ← get xs tuple.2.2.1
        let orthogonal ← get xs tuple.2.2.2.1
        let cliff ← get xs tuple.2.2.2.2
        let expected ← mkAppM ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput
          #[rank, quadratic, basis, orthogonal, cliff]
        unless ← isDefEq (← inferType input) expected do
          throwError "Primitive cover {tuple.1} changed its SAME rank/quadratic/basis/group/Clifford map"
      let actualFZ ← get xs `FZ
      let actualPair ← get xs `pair
      let actualFinitePair ← get xs `finitePair
      let actualDescent ← get xs `hDescent
      let actualChargeMap ← mkAppM ``Feit.OddDOriginalY0NaturalCoverPairingR67.chargeMap #[actualFZ]
      let composedPair ← mkAppM ``MonoidHom.comp #[actualFinitePair, actualChargeMap]
      unless ← isDefEq (← inferType actualDescent) (← mkEq actualPair composedPair) do
        throwError "Pairing is not the SAME actual finite charge descent"
      logInfo m!"FEIT_EXCEPTIONAL_SAME_PARAMETER_COVER_DESCENT_PASS {zeroIndex}"
      let inclusion ← mkAppM ``Subgroup.subtype #[actualN]
      let chiDomain ← inferType actualChi
      let nSet ← mkAppM ``SetLike.coe #[actualN]
      let nCarrier ← mkAppM ``Subtype #[nSet]
      let originalAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, actualChi, actualRho]
      unless ← isDefEq (← inferType actualHChi) originalAbove do
        throwError "Input hchi is not the SAME original restriction relation"
      let splitAnd (p : Expr) : MetaM (Expr × Expr) := do
        unless p.getAppFn'.isConstOf ``And do throwError "Expected literal result conjunction"
        let args := p.getAppArgs
        unless args.size == 2 do throwError "Malformed result conjunction"
        return (args[0]!, args[1]!)
      let actualOmega ← get xs `omega
      let realization ← mkAppM ``Feit.Irr.realization #[actualChi]
      let central ← mkAppM ``Feit.OrdinaryIrreducibleCharacter.centralCharacter #[realization]
      let centralUnit ← mkAppM ``DFunLike.coe #[central, actualOmega]
      let centralValue ← mkAppM ``Units.val #[centralUnit]
      let square ← mkAppM ``HPow.hPow #[centralValue, mkNatLit 2]
      let complexOne ← mkAppOptM ``OfNat.ofNat
        #[some (← inferType centralValue), some (mkNatLit 1), none]
      let minusOne ← mkAppM ``Neg.neg #[complexOne]
      let chargeEquation ← mkEq square minusOne
      let (chargePart, exponentPart) ← splitAnd e
      unless ← isDefEq chargePart chargeEquation do
        throwError "Result does not square the SAME chi central character at SAME omega"
      unless exponentPart.getAppFn'.isConstOf ``Exists do
        throwError "Expected one actual coefficient exponent"
      let expArgs := exponentPart.getAppArgs
      unless expArgs.size == 2 do throwError "Malformed exponent existential"
      unless ← isDefEq expArgs[0]! (mkConst ``Nat) do throwError "Coefficient exponent is not Nat"
      let .lam _ _ expBody _ := expArgs[1]! | throwError "Expected literal exponent predicate"
      withLocalDeclD `exponent (mkConst ``Nat) fun exponent => do
        let odd ← mkAppM ``Odd #[exponent]
        let groupExponent ← mkAppOptM ``Monoid.exponent #[some actualG, none]
        let coprime ← mkAppM ``Nat.Coprime #[exponent, groupExponent]
        let residue ← mkAppM ``Nat.mod #[exponent, mkNatLit 4]
        let modEquation ← mkEq residue (mkNatLit 1)
        let parameterPower ← mkAppM ``HPow.hPow #[actualSDual, exponent]
        let parameterEquation ← mkEq parameterPower actualSDual
        let mut lineResult := expBody.instantiate1 exponent
        for target in #[odd, coprime, modEquation, parameterEquation] do
          let (part, rest) ← splitAnd lineResult
          unless ← isDefEq part target do
            throwError "Result changed the SAME odd/common/mod4/parameter exponent"
          lineResult := rest
        logInfo m!"FEIT_SAME_VOLUME_SQUARE_EXPONENT_PASS {chargeEquation} {modEquation} {parameterEquation}"
        unless lineResult.getAppFn'.isConstOf ``Exists do throwError "Expected quotient-line existential"
        let args := lineResult.getAppArgs
        unless args.size == 2 do throwError "Unexpected quotient-line existential"
        let nuType := args[0]!
        unless nuType.getAppFn'.isConstOf ``MonoidHom do
          throwError "Quotient line is not a MonoidHom"
        let nuArgs := nuType.getAppArgs
        unless nuArgs.size > 0 do throwError "Missing quotient-line carrier"
        unless ← isDefEq nuArgs[0]! actualG do throwError "Line carrier is not SAME G"
        let .lam _ _ body _ := args[1]! | throwError "Expected literal line predicate"
        withLocalDeclD `nu nuType fun nu => do
          let trivial ← withLocalDeclD `n nCarrier fun n => do
            let nG ← mkAppM ``DFunLike.coe #[inclusion, n]
            let applied ← mkAppM ``DFunLike.coe #[nu, nG]
            let one ← mkAppOptM ``OfNat.ofNat
              #[some (← inferType applied), some (mkNatLit 1), none]
            let equation ← mkEq applied one
            mkForallFVars #[n] equation
          let conjugate ← mkAppM ``Feit.Irr.galoisConjugate #[actualHG, actualSigma, actualRho]
          let twisted ← mkAppM ``Feit.Irr.twist #[actualRho, nu]
          let twistEquation ← mkEq conjugate twisted
          let packet ← withLocalDeclD `psi chiDomain fun psi => do
            let conjugatePsi ← mkAppM ``Feit.Irr.galoisConjugate #[actualHN, actualSigma, psi]
            let left ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, conjugatePsi, actualRho]
            let right ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, psi, actualRho]
            let equivalence ← mkAppM ``Iff #[left, right]
            mkForallFVars #[psi] equivalence
          let conjugateChi ← mkAppM ``Feit.Irr.galoisConjugate #[actualHN, actualSigma, actualChi]
          let selected ← mkAppM ``Feit.Irr.LiesAbove #[inclusion, conjugateChi, actualRho]
          let lastTwo ← mkAppM ``And #[packet, selected]
          let lastThree ← mkAppM ``And #[twistEquation, lastTwo]
          let target ← mkAppM ``And #[trivial, lastThree]
          unless ← isDefEq (body.instantiate1 nu) target do
            throwError "Result changed SAME line/twist/packet/prescribed-chi semantics"
          logInfo m!"FEIT_SAME_CHARACTER_PACKET_RESULT_PASS {target}"
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) :
        MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original telescope exceeds256 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hinverts, `hInverter, `hRational, `hconjugator, `hlabel,
              `hcoeff, `hpacket, `htwist, `hcharge, `hcomponentR, `hcomponentGR,
              `hs2, `hs4, `hfour, `hmod, `hChargeSquare, `hPairSquare,
              `hNatDelta, `hDelta, `hOmega, `hResult, `hfield, `hmatched, `allSource].contains n then
            throwError "Unexpected supplied selected outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n}: {t}"
            if required.contains n then logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
            let found ← visit fuel (body.instantiate1 x) (xs.push (n, x))
            return (found.1.push n, found.2)
        | .letE n t v body _ =>
          unless contexts.contains n do throwError "Unexpected original context {n}"
          logInfo m!"FEIT_TELESCOPE_LET {n}: {t} := {v}"
          withLetDecl n t v fun x => do
            let found ← visit fuel (body.instantiate1 x) (xs.push (n, x))
            return (found.1, found.2.push n)
        | .mdata _ body => visit fuel body xs
        | _ =>
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          checkResult e xs
          return (#[], #[])
    let found ← visit 256 info.type #[]
    for n in required do
      unless (found.1.filter (· == n)).size == 1 do
        throwError "Expected exactly one original input {n}"
    for n in contexts do
      unless (found.2.filter (· == n)).size == 1 do
        throwError "Expected exactly one constructed context {n}"
    unless found.1.size == 161 && found.2.size == 0 do
      throwError "Expected161 actual domains and0 constructed contexts"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {found.1.size} domains; {required.size} names; {found.2.size} contexts"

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
  let moduleName := `Feit.OddDOriginalY1ExceptionalVolumePacketR67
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
      throwError "Unexpected valueless inventory declaration {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
