import Feit.AxiomGate
import Feit.OddDOriginalY0FixedCentreR67

/-! Fresh strict audit of the original centre deduction. The raw main result
is reconstructed at the same fields/maps. All cached helper TYPES, universe
parameters and axioms are printed; parent proofs are not rebuilt. All current
module stored values and generated declarations remain mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0FixedCentreR67
    let selected := #[Lean.mkPrivateNameCore ns (ns ++ `even_numerator_image),
      Lean.mkPrivateNameCore ns (ns ++ `centre_words_from_numerators),
      ns ++ `original_four_centre_words, ns ++ `original_fixed_centre,
      ns ++ `quotient_frobenius_eq]
    for declaration in selected do
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing selected stored value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
          !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
          !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Selected placeholder {declaration}"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {← Lean.collectAxioms declaration}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
      forallTelescope info.type fun xs conclusion => do
        for x in xs do logInfo m!"FEIT_TELESCOPE_BINDER {declaration}: {x}: {← inferType x}"
        logInfo m!"FEIT_TELESCOPE_CONCLUSION {declaration}: {conclusion}"

feit_assert_module_axioms Feit.OddDOriginalY0FixedCentreR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0FixedCentreR67.original_four_centre_words
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0FixedCentreR67.original_fixed_centre
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0FixedCentreR67.quotient_frobenius_eq

run_cmd do
  let parent := `Feit.OddDOriginalY0NaturalCoverPairingR67
  let environment ← getEnv
  let some parentIndex := environment.getModuleIdx? parent
    | throwError "Missing exact cached A5 module"
  let some parentData := environment.header.moduleData[parentIndex.toNat]?
    | throwError "Missing exact cached A5 inventory"
  for suffix in #[`rootLattice_iff_sum_even,`scalar_numerator_parity,
      `natural_scalar_action,`natural_coordinate_sign,`even_of_sign_one,
      `odd_of_sign_neg_one,`primitive_eight_neg_one_ne_one] do
    let declaration := Lean.mkPrivateNameCore parent (parent ++ suffix)
    unless parentData.constNames.contains declaration do
      throwError "Private cached declaration outside actual A5 inventory {declaration}"
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing cached stored proof {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
        !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Cached stored placeholder {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for a in axioms do
      unless #[`propext,`Classical.choice,`Quot.sound].contains a do
        throwError "Unexpected cached axiom {a} in {declaration}"
    logInfo m!"FEIT_CACHED_TYPE {declaration}: levels={info.levelParams}; TYPE={info.type}"
    logInfo m!"FEIT_CACHED_AXIOMS {declaration}: {axioms}"

run_cmd do
  liftTermElabM do
    let target := `Feit.OddDOriginalY0FixedCentreR67.original_fixed_centre
    let required : Array Name := #[`K,`V,`C,`HPrimal,`N,`n,`hn,`Q,`B,`SO,
      `cliffPrimal,`primalCover,`iN,`hInjectiveN,`iNZ,`hCentreInclusion,`z0,`omega,
      `hz02,`hz0ne,`hPrimalScalar,`EPrimal,`hPrimalUnit,`hPrimalOrthogonal,
      `volumeCoeff,`hPrimalVolume,`zeta,`hZeta,`FPrimal,`hFixedPointsN,`TReg,
      `jReg,`FTReg,`FZPrimal,`hFZPrimal,`hjFReg]
    let forbidden : Array Name := #[`hwords,`hCentreWords,`hcentre,`hCentreFixed,
      `hcard,`hCardFour,`hf,`hOutcome,`hOrbit,`hActor,`hPacket,`hLangH,`hLangT]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some p := xs.find? (fun p => p.1 == n)
        | throwError "Missing SAME primal input {n}"
      return p.2
    let app (f x : Expr) : MetaM Expr := mkAppM ``DFunLike.coe #[f,x]
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) : MetaM Nat := do
      match fuel with
      | 0 => throwError "Main centre telescope exceeds128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if forbidden.contains n then throwError "Supplied original outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_CENTRE_INPUT {n}: {t}"
            return (← visit fuel (body.instantiate1 x) (xs.push (n,x))) + 1
        | .letE .. => throwError "Unexpected outer let in original centre theorem"
        | .mdata _ body => visit fuel body xs
        | _ =>
          for n in required do
            unless (xs.filter (fun p => p.1 == n)).size == 1 do
              throwError "Expected exactly one original input {n}"
          let H ← get xs `HPrimal
          let T ← get xs `TReg
          let iNZ ← get xs `iNZ
          let z0 ← get xs `z0
          let omega ← get xs `omega
          let F ← get xs `FPrimal
          let FT ← get xs `FTReg
          let FZ ← get xs `FZPrimal
          let j ← get xs `jReg
          let z ← app iNZ z0
          let w ← app iNZ omega
          let centreType ← inferType z
          let word ← mkAppM ``Feit.OddDOriginalDiagonalQuotientR57.centreWord #[z,w]
          let surj ← mkAppM ``Function.Surjective #[word]
          let card ← mkAppM ``Nat.card #[centreType]
          let cardFour ← mkEq card (mkNatLit 4)
          let fixedH ← withLocalDeclD `c centreType fun c => do
            let cv ← mkAppM ``Subtype.val #[c]
            mkForallFVars #[c] (← mkEq (← app F cv) cv)
          let fixedZ ← withLocalDeclD `c centreType fun c => do
            mkForallFVars #[c] (← mkEq (← app FZ c) c)
          let fixedT ← withLocalDeclD `c centreType fun c => do
            let jc ← app j c
            mkForallFVars #[c] (← mkEq (← app FT jc) jc)
          let diagonal ← mkAppM ``Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel #[j]
          let productType ← mkAppM ``Prod #[H,T]
          let productMap ← mkAppM ``MonoidHom.prodMap #[F,FT]
          let fixedDiagonal ← withLocalDeclD `x productType fun x => do
            let membership ← mkAppM ``SetLike.coe #[diagonal,x]
            let eq ← mkEq (← app productMap x) x
            mkForallFVars #[x] (← mkArrow membership eq)
          let expected := mkApp2 (mkConst ``And) surj
            (mkApp2 (mkConst ``And) cardFour
              (mkApp2 (mkConst ``And) fixedH
                (mkApp2 (mkConst ``And) fixedZ (mkApp2 (mkConst ``And) fixedT fixedDiagonal))))
          unless ← isDefEq e expected do
            throwError "Original SAME centre/fixed-map conclusion differs"
          let cover ← get xs `primalCover
          let coverExpected ← mkAppM ``Feit.OddDOriginalY0NaturalCoverPairingR67.NaturalCoverInput
            #[(← get xs `n),(← get xs `Q),(← get xs `B),(← get xs `SO),(← get xs `cliffPrimal)]
          unless ← isDefEq (← inferType cover) coverExpected do
            throwError "Natural cover is not SAME original quadratic/basis/Clifford data"
          for n in #[`hCentreInclusion,`hPrimalScalar,`hPrimalVolume,`hFixedPointsN,`hFZPrimal,`hjFReg] do
            logInfo m!"FEIT_CENTRE_DICTIONARY {n}: {← inferType (← get xs n)}"
          logInfo m!"FEIT_STORED_CENTRE_CONCLUSION {e}"
          return 0
    let count ← visit 128 (← getConstInfo target).type #[]
    unless count == 45 do throwError "Expected45 centre inputs, got{count}"
    logInfo m!"FEIT_STORED_CENTRE_PASS {target}: forall={count}; required={required.size}; outerLets=0"

run_cmd do
  liftTermElabM do
    let ns := `Feit.OddDOriginalY0FixedCentreR67
    let a5 := `Feit.OddDOriginalY0NaturalCoverPairingR67
    let priv (n : Name) := Lean.mkPrivateNameCore ns (ns ++ n)
    let cached (n : Name) := Lean.mkPrivateNameCore a5 (a5 ++ n)
    let scan (label : Name) (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then throwError "Raw centre scan exceeded65536 nodes {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ => if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t b _ | .forallE _ t b _ => pending := t :: b :: pending
          | .letE _ t v b _ => pending := t :: v :: b :: pending
          | .mdata _ b => pending := b :: pending
          | .proj n i b =>
            if n == a5 ++ `NaturalCoverInput then
              let some si := Lean.getStructureInfo? (← getEnv) n
                | throwError "Missing exact natural-cover structure"
              let some projection := si.getProjFn? i
                | throwError "Missing exact natural-cover projection"
              if !found.contains projection then found := found.push projection
            pending := b :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CENTRE_SCAN {label}: distinctNodes={(65536-fuel : Nat)}"
      return found
    for (target,required) in #[
      (priv `even_numerator_image, #[cached `rootLattice_iff_sum_even]),
      (priv `centre_words_from_numerators, #[cached `scalar_numerator_parity,priv `even_numerator_image]),
      (ns ++ `original_four_centre_words, #[priv `centre_words_from_numerators,
        cached `natural_scalar_action,cached `natural_coordinate_sign,cached `even_of_sign_one,
        cached `odd_of_sign_neg_one,cached `primitive_eight_neg_one_ne_one,
        a5 ++ `NaturalCoverInput.centre_surjective,a5 ++ `NaturalCoverInput.centre_kernel,
        a5 ++ `NaturalCoverInput.full_frame_rule,`Feit.OddDOriginalDiagonalQuotientR57.centre_card_four]),
      (ns ++ `original_fixed_centre, #[ns ++ `original_four_centre_words,
        `Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed])
    ] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing centre provider VALUE {target}"
      let found ← scan target value
      for n in required do
        unless found.contains n do throwError "Missing original centre provider {n} in {target}"
      logInfo m!"FEIT_CENTRE_PROVIDER_PASS {target}: {required}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0FixedCentreR67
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
