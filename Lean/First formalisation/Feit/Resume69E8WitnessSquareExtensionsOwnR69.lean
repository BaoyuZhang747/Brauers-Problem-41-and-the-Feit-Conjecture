import Feit.AxiomGate
import Feit.E8WitnessSquareExtensionsR69

/-! Exact audit of a reusable tensor-witness adapter, not whole E8 acceptance.
The complete public telescope and result are reconstructed below. The literal
stored parent call must use the SAME rationalEquiv K/mat/param/rho0/Psi and
the SAME response family. The supplied Nonempty Witness remains an explicit
input here; original witness production belongs to the next application.
No imported proof body is unfolded by any provider scan. -/
noncomputable section
open scoped TensorProduct Classical
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E8WitnessSquareExtensionsOwnR69
open Representation CoxeterHeckePresentationR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

private def expectedResult
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    {K G V κ : Type*} [Field K] [CharZero K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V]
    (mat : CoxeterMatrix κ) (param : κ → ℚ) (s : ℚ)
    (rho0 : Representation K G V)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat (fun i => (param i : K)) ≃ₐ[K]
      IntertwiningMap rho0 rho0)
    (phi : MulAut G) (E : Representation K (Ambient phi) V)
    (hrest : ∀ g, E (SemidirectProduct.inl g) = rho0 g)
    (Response : (K ≃+* K) → Type*)
    (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
    (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
    (Allowed : (K ≃+* K) → Prop)
    (hresponse : ∀ sigma, Allowed sigma →
      ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho0 (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho0 Psi) sigma (S sigma response))
    (hreturnE : ∀ sigma response a x, S sigma response (E a x) =
      (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • E a (S sigma response x))
    (hTensorWitness : Nonempty (RationalA4TensorWitnessR21.Witness K mat param rho0 Psi s
      (Representation.asGroupHom E (generatorElement phi)))) : Prop :=
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho0 Psi)
    let genUnit := Representation.asGroupHom E (generatorElement phi)
    RationalA4TensorActionR19.Holds s hs rho0 alphaT genUnit ∧
    (4 ∣ orderOf phi →
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho0 alphaT
        ∃ j0 : ∀ k, pn k,
        ∀ {W : Type*} [AddCommGroup W] [Module K W]
          (tau : Representation K G W) [IsIrreducible tau]
          (f : IntertwiningMap tau rho0), f ≠ 0 →
        ∃ k, ∃ t : Representation.Equiv tau
            (rationalImage pn ET rho0 alphaT k (j0 k)).range.toRepresentation,
          ∃ B : (Matrix (pn k) (pn k) K)ˣ,
            ∃ b : Matrix (pn k) (pn k) ℚ,
              B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
              ∃ R : Representation K (Ambient (phi ^ 2)) W,
                IsIrreducible R ∧
                (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
                (∀ x, (t (R (generatorElement (phi ^ 2)) x) : V) =
                  ((genUnit) ^ 2).val (component pn rho0 Phi k B.inv (t x : V))) ∧
                ∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      rho0 alphaT sigma (S sigma response) ∧
                    (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                    ∀ a x, U (R a x) =
                      (CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
                        (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
                        R a (U x))

run_cmd do
  liftTermElabM do
    let target := `Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness
    for declaration in #[target, ``expectedResult] do
      let info ← getConstInfo declaration
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing selected stored value {declaration}"
      if declaration == target then
        match info with
        | .thmInfo _ => pure ()
        | _ => throwError "Adapter must be an ordinary theorem"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
          !info.type.hasMVar && !info.type.hasFVar && !value.hasSorry &&
          !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Selected expression has a placeholder/free variable {declaration}"
      logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
      logInfo m!"FEIT_SELECTED_LEVELS {declaration}: {info.levelParams}"
      logInfo m!"FEIT_SELECTED_TYPE {declaration}: {info.type}"
      withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.explicit false) do
        logInfo m!"FEIT_SELECTED_BODY {declaration}: {value}"
      let axioms ← Lean.collectAxioms declaration
      for dependency in axioms do
        unless dependency == ``propext || dependency == ``Classical.choice || dependency == ``Quot.sound do
          throwError "Nonstandard selected axiom {declaration}: {dependency}"
      logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"

feit_assert_module_axioms Feit.E8WitnessSquareExtensionsR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness
feit_report_type Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness

run_cmd do
  liftTermElabM do
    let target := `Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness
    let info ← getConstInfo target
    let expectedConstant ← mkConstWithFreshMVarLevels ``expectedResult
    let expectedType ← inferType expectedConstant
    forallTelescope expectedType fun parameters _ => do
      unless parameters.size == 27 do
        throwError "Unexpected reconstructed telescope {parameters.size}"
      let whole ← mkForallFVars parameters (mkAppN expectedConstant parameters)
      unless ← isDefEq info.type whole do
        throwError "Entire adapter domain/result differs from literal SAME-Psi contract"
    forallTelescope info.type fun inputs conclusion => do
      unless inputs.size == 27 do throwError "Unexpected public telescope {inputs.size}"
      let names : Array Name := #[`hBasis,`hAbsolute,`K,`G,`V,`κ,
        `mat,`param,`s,`rho0,`Psi,`phi,`E,`hrest,`Response,`S,`nu,`Allowed,
        `hresponse,`hreturnE,`hTensorWitness]
      let mut actualNames : Array Name := #[]
      for input in inputs do
        let localDecl ← getFVarLocalDecl input
        if localDecl.binderInfo != .instImplicit then
          actualNames := actualNames.push localDecl.userName
        logInfo m!"FEIT_ORIGINAL_DOMAIN {localDecl.userName}: {localDecl.type}"
      unless actualNames == names do
        throwError "Ordered original input names changed: {actualNames}"
      let witnessType ← inferType inputs[26]!
      unless witnessType.isAppOfArity ``Nonempty 1 do
        throwError "Tensor premise must remain Nonempty of a fixed Witness"
      unless witnessType.getAppArgs[0]!.getAppFn.isConstOf
          ``Feit.RationalA4TensorWitnessR21.Witness do
        throwError "Tensor premise uses a different record"
      logInfo m!"FEIT_EXACT_WITNESS_DOMAIN {witnessType}"
      logInfo m!"FEIT_ORIGINAL_RESULT {conclusion}"
      logInfo "FEIT_ENTIRE_ADAPTER_TYPE true foralls=27 named=21 constructedRationalEquiv=true NonemptyWitnessExplicit=true"

run_cmd do
  liftTermElabM do
    let target := `Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness
    let provider := Lean.mkPrivateNameCore `Feit.E8FiveTensorSquareSourceR54
      `Feit.E8FiveTensorSquareSourceR54.tensor_square_extensions
    let parent ← getConstInfo provider
    let some parentValue := parent.value? (allowOpaque := true)
      | throwError "Exact cached private provider has no stored value"
    match parent with
    | .thmInfo _ => pure ()
    | _ => throwError "Private provider is not an ordinary theorem"
    unless !parent.type.hasSorry && !parent.type.hasSyntheticSorry &&
        !parent.type.hasMVar && !parent.type.hasFVar && !parentValue.hasSorry &&
        !parentValue.hasSyntheticSorry && !parentValue.hasMVar && !parentValue.hasFVar do
      throwError "Exact cached provider has a placeholder/free variable"
    logInfo m!"FEIT_CACHED_PROVIDER_LEVELS {provider}: {parent.levelParams}"
    logInfo m!"FEIT_CACHED_PROVIDER_TYPE {provider}: {parent.type}"
    logInfo m!"FEIT_CACHED_PROVIDER_FLAGS {provider} allEightFalse=true"
    let some value := (← getConstInfo target).value? (allowOpaque := true)
      | throwError "Missing adapter stored proof"
    lambdaTelescope value fun inputs body => do
      unless inputs.size == 27 do throwError "Unexpected stored adapter lambda count {inputs.size}"
      let some call := body.find? (fun e => e.isAppOfArity provider 27)
        | throwError "Missing fully applied private R54 provider in literal adapter VALUE"
      let arguments := call.getAppArgs
      for i in [:26] do
        if i != 16 then
          unless ← isDefEq arguments[i]! inputs[i]! do
            throwError "Stored private provider changed SAME input at position {i}"
      let alphaH ← mkAppM ``Feit.HeckeRationalActionRecognitionR18.rationalEquiv
        #[inputs[2]!, inputs[12]!, inputs[13]!, inputs[15]!, inputs[16]!]
      unless ← isDefEq arguments[16]! alphaH do
        throwError "Stored provider is not the rationalEquiv constructed from SAME Psi"
      let conversion := arguments[26]!
      unless (conversion.find? (fun e => e.isFVar && e.fvarId! == inputs[26]!.fvarId!)).isSome do
        throwError "Stored tensor conversion does not consume SAME supplied witness"
      unless (conversion.find? (fun e => e.getAppFn.isConstOf ``Nonempty.elim)).isSome do
        throwError "Stored witness conversion is not the supplied Nonempty elimination"
      logInfo m!"FEIT_CONSTRUCTED_RATIONAL_EQUIV {arguments[16]!}"
      withOptions (fun o => o.setBool `pp.proofs true) do
        logInfo m!"FEIT_WITNESS_CONVERSION {conversion}"
        logInfo m!"FEIT_PRIVATE_PROVIDER_APPLICATION {call}"
      logInfo m!"FEIT_PRIVATE_PROVIDER_VALUE_PASS {provider} arity=27 sameSlots=25 constructedSlot=16 witnessSlot=26 noImportedBodyExpansion=true"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8WitnessSquareExtensionsR69
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing current module inventory"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing current module data"
  unless moduleData.constNames.contains (moduleName ++ `square_extensions_of_witness) do
    throwError "Current inventory omitted the selected adapter"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Owned inventory TYPE has a placeholder {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
        throwError "Owned inventory VALUE has a placeholder {declaration}"
      logInfo m!"FEIT_STORED_VALUE_CHECKED {declaration}"
    else
      match info with
      | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
          logInfo m!"FEIT_INTRINSIC_NO_STORED_VALUE {declaration}"
      | _ => throwError "Missing mandatory owned value {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
  logInfo m!"FEIT_UNFILTERED_OWNED_INVENTORY count={moduleData.constNames.size}"

end Feit.Resume69E8WitnessSquareExtensionsOwnR69
