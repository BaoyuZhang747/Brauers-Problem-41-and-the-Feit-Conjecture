import Feit.CarterCoefficientRealizationOfReturnR19
import Feit.E8OriginalPrincipalSelectedBaseR57

/-! Draft-only same-return original principal base application.

The GIVEN Xi and W feed the retained R19 producer exactly once. Its one T and
entire coefficient-model/normalization/parameter/operator tuple are returned
unchanged, with the native restricted-base equality attached to this T using
its own extreme-ray and cone-generation proofs. No second W or T is selected.

The original rational Borel/root dictionary remains explicit. This draft
does not supply its inhabitant, an eight-root labeling, the wall/tau matrix
identification, or the final actor continuation. Kalg denotes the algebraic
model field; the retained local K denotes the finite cyclotomic model field.
Irreducibility/cuspidality are retained proof data at the same principal rho.
J, d and hJ stay abstract in the large carrier and tuple exactly as in R19.
The visible equalities J=empty, d=1 and HEq rho with the literal principal
representation are used only by the small selected-base comparison. Original
application supplies empty/1/empty_subset/rfl/HEq.rfl and preserves the GIVEN
return, not a new choice.
This bounded join does not rerun the prior lower-character construction. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalPrincipalReturnBaseR57
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterGammaCanonicalReflectionR17 CarterRelativeActionR14
open CarterOffGammaRawReverseR15 CarterArbitraryMovingThetaR15
open CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open CarterOriginalPositiveConjugateR16 ParabolicLeviProjectionR13
open CyclicLiftSourceTransportR14 (lowerHom)
open CarterGammaInvariantFormR17 CarterGammaReflectionGenerationR17
open CarterGammaWordMinimumR17 CarterGammaCoxeterPresentationR17
open FinitePositiveConeGeneratorsR17 PositiveExtremeRayR17


namespace ReturnBoundary

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))

local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 00_BEFORE_CARRIER_HEADER"
    (← IO.getStderr).flush

/-- A stored type boundary for precisely the retained return witness.
Both J and d remain abstract here. No witness is chosen or reconstructed. -/
def Carrier (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) : Type _ :=
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  CarterExtremeFamilyReturnR18.FamilyReturn
    C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 10_AFTER_CARRIER_BEFORE_EQUIV_HEADER"
    (← IO.getStderr).flush

/-- Literal identity in both directions. The original caller wraps its GIVEN
return with equiv.symm; applying equiv recovers that exact return by rfl. -/
def equiv (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1) :
    Carrier C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl ≃
      (letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
        (F.levi_map J) (hn)
       CarterExtremeFamilyReturnR18.FamilyReturn
         C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl) :=
  Equiv.refl _


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 20_AFTER_EQUIV_DECLARATION"
    (← IO.getStderr).flush

end ReturnBoundary

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hstruct : StructuralDomain C p)
  (hroot : RootTransporterSignature C p) (hlevi : StandardLeviSignature C p)
  (hproduct : ReducedWordProductSignature C p)
  (htwo : FixedBaseTwoSignature C p)
  (hunramified : FixedBaseUnramifiedSignature C p)
  (hequal : FixedBaseEqualDegreeSignature C p)
  (hG1 : ReducedGeometrySignature C p) (hG2 : AdditiveGeometrySignature C p)
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin) (J : Finset I) (hJ : J ⊆ b.support)
  (hJempty : J = ∅) {d : ℕ} (hd : d = 1)
  (lam : C.levi ∅ →* ℂˣ)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hprincipal : HEq rho (linearCharacterRepresentation lam))

variable (u : D.W) (hu : C.imageSimple u J = J)
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

  (hwhole : ∀ w : D.W, pairStabilizes C J rho w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "FM" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "K" => FiniteCyclotomicRealisation.field (FM)
local notation "rhoK" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext hirr hB
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "RK" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (rhoK) (LeviSplit.projection (LeviGeometry.full (hg) b J hJ)))
local notation "Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local notation "comparison" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ

variable (Kalg : Type) [Field Kalg]
  (Dstar : Grp (Over (Spec (CommRingCat.of Kalg))))
  (L : AddSubgroup TypeA4PairGlueLatticeR20.WeightPair)
  (coordinates : E8A4PairCentralIsogenyStatementR57.TorusCoordinates Kalg L Dstar)
  (sD : AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X))
  (hinput : E8OriginalPrincipalRootDictionaryR57.OriginalPrincipalRootInput
    Kalg Dstar L coordinates C (hg) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction)
  (hpointOrder : orderOf sD = 5)
  (Qroot : RootPairing
    {a : I // E8OriginalPrincipalRootDictionaryR57.rootValue
      Kalg Dstar L coordinates (rootStar a) sD = 1} ℚ X Y)
  (beta : Qroot.Base)
  (hQroot : ∀ a, Qroot.root a = P.root a.val)
  (hrootPositive : ∀ a, beta.IsPos a ↔ b.IsPos a.val)


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 30_BEFORE_SELECTED_BASE_HEADER"
    (← IO.getStderr).flush

include hinput hpointOrder hQroot hrootPositive hprincipal hJempty hd in
/-- Only this small selected-base comparison transports J to the empty
Levi and d to one. The large return carrier, Xi and R19 tuple retain
abstract J/d and the GIVEN hJ proof. -/
private theorem selected_base_of_empty
    (T : Finset (X ⧸ C.rootSpan J))
    (hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
      NonnegativeCombination T q) :
    T = beta.support.image ((C.rootSpan J).mkQ ∘ Qroot.root) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 40_SELECTED_BASE_TACTIC_ENTRY"
      (← IO.getStderr).flush
  cases hd
  cases hJempty
  have hprincipalEq : rho = linearCharacterRepresentation lam := eq_of_heq hprincipal
  have hraysPrincipal : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) (∅ : Finset I)
        (linearCharacterRepresentation lam)) q := by
    simpa only [hprincipalEq] using hrays
  have hgenPrincipal : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) (∅ : Finset I)
      (linearCharacterRepresentation lam), NonnegativeCombination T q := by
    simpa only [hprincipalEq] using hgen
  exact E8OriginalPrincipalSelectedBaseR57.selected_eq_original_base
    Kalg Dstar L coordinates C (hg) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction hinput hpointOrder
    Qroot beta hQroot hrootPositive T hraysPrincipal hgenPrincipal



-- Read-only origin diagnostic; no message clearing, proof change or trust override.
run_cmd do
  let declaration ← Lean.resolveGlobalConstNoOverloadCore `Feit.E8OriginalPrincipalReturnBaseR57.selected_base_of_empty
  Lean.Elab.Command.liftTermElabM do
    let info ← Lean.getConstInfo declaration
    let inspect : String → Lean.Expr → Lean.Elab.Term.TermElabM Unit := fun side expr => do
      let countRef ← IO.mkRef (0 : Nat)
      let seenRef ← IO.mkRef ([] : List String)
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_FLAGS {declaration} {side} sorry={expr.hasSorry} synthetic={expr.hasSyntheticSorry} mvar={expr.hasMVar}"
        (← IO.getStderr).flush
      Lean.withOptions (fun options => options.setBool `pp.sorrySource true
          |>.setBool `pp.explicit false |>.setBool `pp.deepTerms false
          |>.setNat `pp.maxSteps 2000) do
        Lean.Meta.forEachSorryM expr fun hole => do
          countRef.modify (· + 1)
          let origin := match Lean.Meta.isLabeledSorry? hole with
            | some view => match view.module? with
              | some loc => s!"{loc.module}:{loc.range.pos.line}:{loc.range.pos.column}"
              | none => "unlocated-label"
            | none => "unlabeled"
          let holeFormat ← Lean.Meta.ppExpr hole
          let holeType ← Lean.Meta.inferType hole
          let typeFormat ← Lean.Meta.ppExpr holeType
          let holeText := String.ofList (holeFormat.pretty.toList.take 600)
          let typeText := String.ofList (typeFormat.pretty.toList.take 1200)
          let descriptor := s!"synthetic={hole.isSyntheticSorry} origin={origin} term={holeText} type-prefix={typeText}"
          let seen ← seenRef.get
          unless seen.contains descriptor do
            seenRef.set (descriptor :: seen)
            if seen.length < 32 then
              liftM (m := IO) do
                IO.eprintln s!"FEIT_RETURN_SORRY_ORIGIN {declaration} {side} {descriptor}"
                (← IO.getStderr).flush
      let count ← countRef.get
      let seen ← seenRef.get
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_COUNTS {declaration} {side} visited={count} distinct-descriptors={seen.length} printed={min seen.length 32}"
        (← IO.getStderr).flush
    inspect "TYPE" info.type
    match info.value? (allowOpaque := true) with
    | some value => inspect "VALUE" value
    | none =>
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_VALUE_UNAVAILABLE {declaration}"
        (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 50_AFTER_SELECTED_BASE_BEFORE_MAIN_HEADER"
    (← IO.getStderr).flush

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole hinput hpointOrder hQroot hrootPositive hprincipal hJempty hd in
theorem exists_original_base_for_return
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W : ReturnBoundary.Carrier (d := d)
      C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let Wraw := (ReturnBoundary.equiv C hstruct hroot hlevi
      F J hJ u hu rho hirr Xi hext hB r horder hweyl) W
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    T = beta.support.image ((C.rootSpan J).mkQ ∘ Qroot.root) ∧
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let tuples := fun i : T => Wraw.normalizations.data (rayIndex i)
    let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
    ∃ cs : CoxeterSystem M (InvolutionWordLengthR17.generated
      (simple C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall)),
      (∀ i : T, cs.simple i =
        generator C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall i) ∧
      (∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho) ∧
      Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) =
        rootSpace C (hg) (allBaseChoices C) J rho ∧
      (∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
        NonnegativeCombination T q) ∧
      generatorSubgroup C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T =
        CarterGammaSimpleFamilyR17.reflectionSubgroup
          C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho ∧
      (∀ a ∈ Gamma C (hg) (allBaseChoices C) J rho, relativeRoot C J a ∈ T →
        ∃ beta : P.Base, insert a J ⊆ beta.support ∧
          ∀ c ∈ Gamma C (hg) (allBaseChoices C) J rho, beta.IsPos c ↔ b.IsPos c) ∧
      ∃ A : T → Representation.IntertwiningMap R R, ∃ param : T → ℚ,
        (∀ i : T,
          A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
            (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
              (allBaseChoices C) J rho i (hTall i i.property))) ∧
          A i ≠ 0 ∧ 1 < param i ∧
          (A i).toLinearMap * (A i).toLinearMap =
            ((param i : ℂ) - 1) • (A i).toLinearMap +
              (param i : ℂ) • (1 : Module.End ℂ
                (Representation.coindV (C.parabolic b J).subtype X₀)) ∧
          LinearIndependent ℂ ![(A i).toLinearMap, 1]) ∧
        (∀ i j : T,
          CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M i j) =
            CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M j i)) ∧
        (∀ i j : T, ¬Even (M i j) → param i = param j) ∧
        ∃ Q : (Module.End ℂ CP)ˣ, ∃ tau : Equiv.Perm ↥T,
          Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
            (hroot hstruct) (hg) F J hJ u hu rho Xi hext Wraw.extension.z ∧ Q ^ r = 1 ∧
          (∀ i : T,
            (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
              c • (tau i : X ⧸ C.rootSpan J)) ∧
            Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
            param i = param (tau i)) ∧
          ∃ hM : ∀ i j, M (tau i) (tau j) = M i j,
          ∃ hp : ∀ i, param (tau i) = param i,
          let qK := fun i : T => (param i : K)
          let qC := fun i : T => algebraMap K ℂ (qK i)
          let hpC : ∀ i, qC (tau i) = qC i := fun i =>
            congrArg (fun a : ℚ => algebraMap K ℂ (a : K)) (hp i)
          let deltaC := HeckeDiagramAutomorphismR18.automorphism ℂ M qC tau hM hpC
          ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ M qC ≃ₐ[ℂ]
              Representation.IntertwiningMap R R,
            (∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ M qC i) = A i) ∧
            (∀ x, Q.val.comp ((Phi x).toLinearMap.comp Q.inv) =
              (Phi (deltaC x)).toLinearMap) ∧
            ∃ Psi : CoxeterHeckePresentationR2.Algebra K M qK ≃ₐ[K]
                Representation.IntertwiningMap (RK) (RK),
              (∀ i, (tuples i).2.2.1 = param i) ∧
              (∀ i, (Psi (CoxeterHeckePresentationR2.generator K M qK i)).toLinearMap =
                (tuples i).2.2.2) ∧
              (∀ z : ℂ ⊗[K] CoxeterHeckePresentationR2.Algebra K M qK,
                comparison (Psi.toLinearMap.baseChange ℂ z) =
                  Phi (HeckeScalarExtensionR18.scalarExtension K ℂ M qK z)) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 60_MAIN_TACTIC_ENTRY"
      (← IO.getStderr).flush
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  let Wraw := (ReturnBoundary.equiv C hstruct hroot hlevi
    F J hJ u hu rho hirr Xi hext hB r horder hweyl) W
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 70_BEFORE_SINGLE_R19"
      (← IO.getStderr).flush
  have hreturn := CarterCoefficientRealizationOfReturnR19.exists_for_return
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hB hpositive hwhole
    r horder hweyl Wraw
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 80_AFTER_SINGLE_R19"
      (← IO.getStderr).flush
  dsimp only at hreturn
  obtain ⟨T, hTall, hlin, hrays, rest⟩ := hreturn
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 90_AFTER_SINGLE_OBTAIN"
      (← IO.getStderr).flush
  have hgen : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
      NonnegativeCombination T q := by
    obtain ⟨_, _, _, _, hgen, _⟩ := rest
    exact hgen
  have hbase := selected_base_of_empty
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (J := J) (hJempty := hJempty) (hd := hd) (lam := lam) (rho := rho) (hprincipal := hprincipal)
    (Kalg := Kalg) (Dstar := Dstar) (L := L) (coordinates := coordinates)
    (sD := sD) (rootStar := rootStar) (rootCoroot := rootCoroot)
    (dualAction := dualAction) (hinput := hinput) (hpointOrder := hpointOrder)
    (Qroot := Qroot) (beta := beta) (hQroot := hQroot) (hrootPositive := hrootPositive)
    T hrays hgen
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 100_AFTER_BASE_COMPARISON"
      (← IO.getStderr).flush
  dsimp only
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 110_BEFORE_FINAL_CONSTRUCTION"
      (← IO.getStderr).flush
  exact ⟨T, hTall, hlin, hrays, hbase, rest⟩
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_RETURN_STAGE 120_AFTER_FINAL_CONSTRUCTION"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_RETURN_STAGE 130_AFTER_MAIN_DECLARATION"
    (← IO.getStderr).flush


-- Read-only origin diagnostic; no message clearing, proof change or trust override.
run_cmd do
  let declaration ← Lean.resolveGlobalConstNoOverloadCore `Feit.E8OriginalPrincipalReturnBaseR57.exists_original_base_for_return
  Lean.Elab.Command.liftTermElabM do
    let info ← Lean.getConstInfo declaration
    let inspect : String → Lean.Expr → Lean.Elab.Term.TermElabM Unit := fun side expr => do
      let countRef ← IO.mkRef (0 : Nat)
      let seenRef ← IO.mkRef ([] : List String)
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_FLAGS {declaration} {side} sorry={expr.hasSorry} synthetic={expr.hasSyntheticSorry} mvar={expr.hasMVar}"
        (← IO.getStderr).flush
      Lean.withOptions (fun options => options.setBool `pp.sorrySource true
          |>.setBool `pp.explicit false |>.setBool `pp.deepTerms false
          |>.setNat `pp.maxSteps 2000) do
        Lean.Meta.forEachSorryM expr fun hole => do
          countRef.modify (· + 1)
          let origin := match Lean.Meta.isLabeledSorry? hole with
            | some view => match view.module? with
              | some loc => s!"{loc.module}:{loc.range.pos.line}:{loc.range.pos.column}"
              | none => "unlocated-label"
            | none => "unlabeled"
          let holeFormat ← Lean.Meta.ppExpr hole
          let holeType ← Lean.Meta.inferType hole
          let typeFormat ← Lean.Meta.ppExpr holeType
          let holeText := String.ofList (holeFormat.pretty.toList.take 600)
          let typeText := String.ofList (typeFormat.pretty.toList.take 1200)
          let descriptor := s!"synthetic={hole.isSyntheticSorry} origin={origin} term={holeText} type-prefix={typeText}"
          let seen ← seenRef.get
          unless seen.contains descriptor do
            seenRef.set (descriptor :: seen)
            if seen.length < 32 then
              liftM (m := IO) do
                IO.eprintln s!"FEIT_RETURN_SORRY_ORIGIN {declaration} {side} {descriptor}"
                (← IO.getStderr).flush
      let count ← countRef.get
      let seen ← seenRef.get
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_COUNTS {declaration} {side} visited={count} distinct-descriptors={seen.length} printed={min seen.length 32}"
        (← IO.getStderr).flush
    inspect "TYPE" info.type
    match info.value? (allowOpaque := true) with
    | some value => inspect "VALUE" value
    | none =>
      liftM (m := IO) do
        IO.eprintln s!"FEIT_RETURN_SORRY_VALUE_UNAVAILABLE {declaration}"
        (← IO.getStderr).flush

end Feit.E8OriginalPrincipalReturnBaseR57
