import Feit.E8OriginalGivenPrincipalMatchedCoreR60
import Feit.E8GivenDeclarationPhaseProbeR61

/-! Direct original split/equal application for the GIVEN character.
The lower extension is selected once, followed by ONE existing full R18
producer. Its generation proof identifies the SAME selected T inside this
proof; no large ReturnBase/Carrier/tensor result is exported or required.
The fixed-data constructors retain W, its normalization, parameter, Psi,
positive action and actual constituent through the matched realization.

The raw root/Borel/rank-one, restricted coordinate/pairing and positive-lift
squares are precise original structural inputs. Canonical Jordan/cover/HC
and paired-isogeny domains remain explicit. No selected-base, matrix-law,
parameter-anchor, arbitrary character map or matched outcome is an input.
Only the split positive-generator-fixed branch is covered. This is an
unadmitted draft pending independent source/own and actual compiler gates. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalGivenPrincipalMatchedR58

section Original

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


variable {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [hSimple : IsSimpleGroup G]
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
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))
  (hpositive : Set.MapsTo (relativeEquiv C (∅ : Finset I) u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)))

  (hwhole : ∀ w : D.W, pairStabilizes C (∅ : Finset I) (linearCharacterRepresentation lam) w ↔
    w ∈ CarterGammaSimpleFamilyR17.reflectionSubgroup
      C hstruct.2.2.2.2.1 (hroot hstruct)
      (original_geometry C hstruct hroot hlevi) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))



local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => (linearCharacterRepresentation lam)
local notation "J" => (∅ : Finset I)
local notation "hJempty" => (Finset.empty_subset b.support)


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


variable {H SC A : Type} [Group H] [Group SC] [Group A] [Fintype A]
  (E : Set (Irr G)) (UH : Set (Irr H)) (UC : Set (Irr SC)) (UA : Set (Irr A))
  (Jcanon : E ≃ UH) (cover : UH ≃ UC) (product : UC ≃ UA × UA)
  (partitions : UA ≃ PartitionJordanStringsR3.PartitionOf 5)
  (q : SC →* H) (e : SC ≃* A × A)
  (hcover : ∀ (v : UH) (c : SC), (cover v).val c = v.val (q c))
  (hproductTrace : ∀ (v : UC) (c : SC), v.val c =
    (product v).1.val (e c).1 * (product v).2.val (e c).2)
  (beta : MulAut H) (gamma : MulAut SC) (a1 a2 : MulAut A)
  (hstable : ∀ v : E, Irr.automorphism F.phi v.val ∈ E)
  (hJ : ∀ (v : E) (h : H),
    (Jcanon ⟨Irr.automorphism F.phi v.val, hstable v⟩).val (beta h) = (Jcanon v).val h)
  (hq : ∀ c : SC, q (gamma c) = beta (q c))
  (hchart : ∀ c : SC, e (gamma c) = (a1 (e c).2, a2 (e c).1))
  (hfix1 : ∀ (v : UA) (x : A), v.val (a1 x) = v.val x)
  (hfix2 : ∀ (v : UA) (x : A), v.val (a2 x) = v.val x)
  (B : Subgroup A)
  (hprincipal : ∀ v : UA, characterInnerProduct (v.val : A → ℂ)
    (inducedCharacterFunction B (fun _ => (1 : ℂ))) ≠ 0)
  (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action F.phi))
  (chi : Irr G)

local notation "familyIrr" => E8OriginalCanonicalPrincipalFamilyR57.characters
  E UH UC UA Jcanon cover product partitions
local notation "familyCharacter" => (fun pair => (familyIrr pair : G → ℂ))

variable
  (hHC : ∀ v : E,
    characterInnerProduct (v.val : G → ℂ)
      (inducedCharacterFunction (C.parabolic b (∅ : Finset I))
        (Representation.character (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset _)))))) =
    characterInnerProduct (fun x : A × A => (cover (Jcanon v)).val (e.symm x))
      (fun x : A × A => inducedCharacterFunction B (fun _ => (1 : ℂ)) x.1 *
        inducedCharacterFunction B (fun _ => (1 : ℂ)) x.2))


variable
  (pi : Multiplicative TypeA4PairGlueLatticeR20.glued →* C.levi (∅ : Finset I))
  (hpi : Function.Surjective pi)
  {ζ : ℂˣ} (hζ : IsPrimitiveRoot ζ 5)
  (hline : ∀ x : TypeA4PairGlueLatticeR20.glued,
    lam (pi (Multiplicative.ofAdd x)) = (TypeA4PairOrderFivePointR20.point hζ x).toMul)
  (hp : p % 5 = 2 ∨ p % 5 = 3)
  (hPhi : ∀ x : TypeA4PairGlueLatticeR20.glued,
    F.phiLevi ∅ (pi (Multiplicative.ofAdd x)) = pi (Multiplicative.ofAdd (p • x)))
  (hN : ∀ x : TypeA4PairGlueLatticeR20.glued,
    CarterMovingLeviEquivR15.leviEquiv C
      (And.left (And.right (And.right (And.right (And.right hstruct)))))
      (hroot hstruct) u ∅ ∅ hu (pi (Multiplicative.ofAdd x)) =
    pi (Multiplicative.ofAdd
      ((TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
        E8FiveOriginalTorusLowerR55.positiveExponent p) x)))


variable (Kalg : Type) [Field Kalg]
  (Dstar : Grp (Over (Spec (CommRingCat.of Kalg))))
  (L : AddSubgroup TypeA4PairGlueLatticeR20.WeightPair)
  (coordinates : E8A4PairCentralIsogenyStatementR57.TorusCoordinates Kalg L Dstar)
  (sD : AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X)
  (rootStar : I → L) (rootCoroot : I → L → ℤ)
  (dualAction : D.W →* MulAut (AlgebraicSchemeActionR8.base Kalg ⟶ Dstar.X))
  (hinput : E8OriginalPrincipalRootDictionaryR57.OriginalPrincipalRootInput
    Kalg Dstar L coordinates C (original_geometry C hstruct hroot hlevi) (allBaseChoices C)
    lam sD rootStar rootCoroot dualAction)
  (hpointOrder : orderOf sD = 5)
  (Qroot : RootPairing
    {a : I // E8OriginalPrincipalRootDictionaryR57.rootValue
      Kalg Dstar L coordinates (rootStar a) sD = 1} ℚ X Y)
  (betaRoot : Qroot.Base)
  (hQroot : ∀ a, Qroot.root a = P.root a.val)
  (hrootPositive : ∀ a, betaRoot.IsPos a ↔ b.IsPos a.val)


variable [hQcrystal : Qroot.IsCrystallographic]
  [hQreduced : Qroot.IsReduced]
  (coordinate : X →ₗ[ℚ] E8A4RestrictedPositiveSupportR58.V)
  (hinj : Function.Injective coordinate)
  (hcoordinatePositive : ∀ a, betaRoot.IsPos a ↔
    E8A4RestrictedPositiveSupportR58.Positive (coordinate (Qroot.root a)))
  (hcoverage : ∀ x, E8A4RestrictedPositiveSupportR58.Positive x →
    ∃ a, coordinate (Qroot.root a) = x)
  (hnatural : ∀ a, coordinate (P.root a) =
    (TypeA4LatticeRationalFormR20.center (rootStar a).val.1,
      TypeA4LatticeRationalFormR20.center (rootStar a).val.2))
  (hpairing : ∀ a a', P.pairing a a' =
    TypeA4PairGlueFormR20.pairForm (rootStar a).val (rootStar a').val)
  (hrootAction : ∀ a, coordinate ((C.rootWeyl u) • P.root a) =
    (TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).1),
      TypeA4LatticeRationalFormR20.center
      (((TypeA4PairPositiveLiftR20.positiveLift.toEquiv ^
        (if p % 5 = 2 then 3 else 1)) (rootStar a).val).2)))



section ReturnConsumer

variable
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (hcusp : Cuspidal C (∅ : Finset I) (linearCharacterRepresentation lam))
  (f : ℕ) (horder : orderOf F.phi = f) (hweyl : u ^ f = 1)
  (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
  (hlam : orderOf lam = 5)
  (fEta : Representation.IntertwiningMap chi.realization.representation
    (Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I)))
      (MonoidHom.comp (linearCharacterRepresentation lam) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support))))))
  (hfEta : fEta ≠ 0) (hchiFixed : ∀ g : G, chi (F.phi g) = chi g)
  (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
  (hcenter : Subgroup.center G = ⊥) (hproper : C.levi (∅ : Finset I) < ⊤)

local notation "r18Hirr" => (linearCharacterRepresentation_irreducible lam)
local notation "r18Hn" => CarterSourceFieldCharacterR15.representative_normalizes
  C (hBN) (hroot hstruct) J u hu
local notation "r18Model" => CyclicLiftFiniteCyclotomicModelR16.model
  F.phi (C.levi J) (C.representative u) rho Xi hext r18Hirr hB
local notation "r18Field" => FiniteCyclotomicRealisation.field (r18Model)
local notation "r18Lower" => CyclicLiftFiniteCyclotomicModelR16.lower
  F.phi (C.levi J) (C.representative u) rho Xi hext r18Hirr hB
local notation "r18Space" => standardInducedSpace C (standardGeometry C (hg)) J hJempty rho
local notation "r18Induced" => Representation.coind (Subgroup.subtype (C.parabolic b J))
  (MonoidHom.comp (r18Lower) (LeviSplit.projection (LeviGeometry.full (hg) b J hJempty)))
local notation "r18Ray" => CarterOriginalExtremeFamilyR18.EligibleRay
  C hstruct hroot hlevi J rho
local notation "r18Comparison" => CarterFiniteModelCommutantR18.comparison
  C J F.phi (C.representative u) rho Xi hext r18Hirr hB (hg) hJempty

include hSimple hproduct htwo hunramified hequal hG1 hG2 hpositive hBasis hAbsolute
  hcusp hpfield hfour hlam fEta hfEta hchiFixed houter hcenter hproper
  hQcrystal hQreduced hinput hpointOrder hQroot hrootPositive
  hinj hcoordinatePositive hcoverage hnatural hpairing hrootAction in
/-- Consume the complete result of the same original R18 call. -/
@[feit_e8_r61_after_typechecking]
private theorem matched_from_original_return
    (hreturn :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (r18Hn)
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJempty).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJempty u hu rho r18Hirr Xi hext hB f horder hweyl,
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    let rayIndex : T → r18Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
    let tuples := fun i : T => W.normalizations.data (rayIndex i)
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
        ∃ Q : (Module.End ℂ r18Space)ˣ, ∃ tau : Equiv.Perm ↥T,
          Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
            (hroot hstruct) (hg) F J hJempty u hu rho Xi hext W.extension.z ∧ Q ^ f = 1 ∧
          (∀ i : T,
            (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
              c • (tau i : X ⧸ C.rootSpan J)) ∧
            Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
            param i = param (tau i)) ∧
          ∃ hM : ∀ i j, M (tau i) (tau j) = M i j,
          ∃ hp : ∀ i, param (tau i) = param i,
          let qK := fun i : T => (param i : r18Field)
          let qC := fun i : T => algebraMap r18Field ℂ (qK i)
          let hpC : ∀ i, qC (tau i) = qC i := fun i =>
            congrArg (fun a : ℚ => algebraMap r18Field ℂ (a : r18Field)) (hp i)
          let deltaC := HeckeDiagramAutomorphismR18.automorphism ℂ M qC tau hM hpC
          ∃ Phi : CoxeterHeckePresentationR2.Algebra ℂ M qC ≃ₐ[ℂ]
              Representation.IntertwiningMap R R,
            (∀ i, Phi (CoxeterHeckePresentationR2.generator ℂ M qC i) = A i) ∧
            (∀ x, Q.val.comp ((Phi x).toLinearMap.comp Q.inv) =
              (Phi (deltaC x)).toLinearMap) ∧
            ∃ Psi : CoxeterHeckePresentationR2.Algebra r18Field M qK ≃ₐ[r18Field]
                Representation.IntertwiningMap (r18Induced) (r18Induced),
              (∀ i, (tuples i).2.2.1 = param i) ∧
              (∀ i, (Psi (CoxeterHeckePresentationR2.generator r18Field M qK i)).toLinearMap =
                (tuples i).2.2.2) ∧
              (∀ z : ℂ ⊗[r18Field] CoxeterHeckePresentationR2.Algebra r18Field M qK,
                r18Comparison (Psi.toLinearMap.baseChange ℂ z) =
                  Phi (HeckeScalarExtensionR18.scalarExtension r18Field ℂ M qK z))) :
    ∃ pairData : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pairData.alpha.field = characterField (Representation.character (linearCharacterRepresentation lam)) := by
  let hirr := linearCharacterRepresentation_irreducible lam
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
      C (hBN) (hroot hstruct) J u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJempty).normal
  dsimp only at hreturn
  obtain ⟨W, T, hTall, hlin, hrays, cs, hcs, hT, hspan, hgen, hgroup, hadapt,
    A0, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hpar,
    Phi, hPhi0, hPhiAction, Psi, hparam, hPsi, hSquare⟩ := hreturn
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 74_AFTER_ONE_RETURN_OBTAIN"
      (← IO.getStderr).flush
  have hbase := E8OriginalPrincipalSelectedBaseR57.selected_eq_original_base
    Kalg Dstar L coordinates C (hg) (allBaseChoices C) lam sD rootStar rootCoroot
    dualAction hinput hpointOrder Qroot betaRoot hQroot hrootPositive T hrays hgen
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 75_AFTER_SELECTED_BASE"
      (← IO.getStderr).flush
  have hSelectedCoxeter :=
    E8OriginalPrincipalSelectedCoxeterActionR58.exists_selected_coxeter_action
      C (hBN) (hroot hstruct) (hg) (allBaseChoices C) rho Qroot betaRoot
      coordinate hinj hcoordinatePositive hcoverage
      ⟨Subtype.val, Subtype.val_injective⟩ hQroot (fun a => (rootStar a).val)
      hnatural hpairing T hbase hTall hlin u hu hrootAction tau
      (fun i => (haction i).1)
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 75A_AFTER_SELECTED_COXETER_APPLICATION"
      (← IO.getStderr).flush
  obtain ⟨ell, hleft, hright, hcross, htau, htauLeft⟩ := hSelectedCoxeter
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 76_AFTER_SELECTED_COXETER"
      (← IO.getStderr).flush
  have hanchor := E8FiveOriginalPrincipalParameterR55.same_family_square_anchor
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F hpfield hfour u hu lam hlam Xi hext hB f horder hweyl
    W T hTall hrays _ param Psi (fun i => (hA i).2.2.1) hPsi (ell (.inl 0))
  have htensor := CarterFiniteModelA4TensorActionR19.exists_tensor_action
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (F := F) («J» := J) (hJ := hJempty) (u := u) (hu := hu)
    («rho» := rho) (hirr := hirr) (Xi := Xi) (hext := hext) (hB := hB)
    (r := f) (horder := horder) (hweyl := hweyl) (W := W)
    (hproduct := hproduct hstruct)
    (rayIndex := fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
    (A := A0) (hA := fun i => (hA i).1)
    (parameter := param) (hp := fun i => (hA i).2.2.1)
    (hquad := fun i => (hA i).2.2.2.1)
    (Q := Q) (hQ := hQ) (tau := tau) (hact := fun i => (haction i).2.1)
    (mat := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
    (hmat := hM) (hparam := hpar) (Psi := Psi) (hPsi := hPsi)
    (hodd := hodd) (ell := ell) (hleft := hleft) (hright := hright)
    (hcross := hcross) (htau := htau) (htauLeft := htauLeft)
    (s := W.extension.z) (hanchor := hanchor)
  obtain ⟨hs, eH, hconstant, hact⟩ := htensor
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 77_AFTER_TENSOR_ACTION"
      (← IO.getStderr).flush
  let Kc := FiniteCyclotomicRealisation.field
    (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi J)
      (C.representative u) rho Xi hext hirr hB)
  let rhoK := CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi J)
    (C.representative u) rho Xi hext hirr hB
  let RK := Representation.coind (Subgroup.subtype (C.parabolic b J))
    (MonoidHom.comp rhoK (LeviSplit.projection (LeviGeometry.full (hg) b J hJempty)))
  let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
  let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
    C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB
    f horder hweyl W.extension
  let tensor : RationalA4TensorWitnessR21.Witness Kc M param RK Psi W.extension.z U :=
    ⟨hs, eH, hconstant, hact⟩
  exact FixedData.matched_from_tensor
    C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB
    f horder hweyl W (fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
    M param Psi W.extension.z hproduct htwo hunramified hequal hG1 hG2
    hcusp hpositive hBasis hAbsolute hPsi tensor hfour Q hQ
    chi fEta hfEta hchiFixed houter hcenter hproper
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 78_AFTER_MATCHED_PAIR"
      (← IO.getStderr).flush

feit_e8_r61_before_section_end

end ReturnConsumer

feit_e8_r61_after_section_end

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 70_BEFORE_PUBLIC_HEADER"
    (← IO.getStderr).flush

include partitions hB hSimple hBasis hAbsolute hproduct htwo hunramified hequal hG1 hG2
  hpositive hwhole hfull hpi hline hp hPhi hN hcover hproductTrace hJ hq hchart
  hfix1 hfix2 hprincipal hHC hQcrystal hQreduced
  hinput hpointOrder hQroot hrootPositive hinj hcoordinatePositive hcoverage
  hnatural hpairing hrootAction in
/-- The GIVEN split principal character, through one original producer. -/
theorem exists_original_given_principal_matched
    (hchi : chi ∈ E) (hchiFixed : ∀ g : G, chi (F.phi g) = chi g)
    (aRoot : I) (f : ℕ) (hFrob : ∀ t : k, F.sigma t = t ^ p)
    (hcard : Fintype.card k = p ^ f)
    (weylAction : D.W →* Equiv.Perm TypeA4PairGlueLatticeR20.glued)
    (hfaithful : Function.Injective weylAction)
    (hactual : weylAction u = TypeA4PairPositiveLiftR20.gluedPositiveLift.toEquiv ^
      E8FiveOriginalTorusLowerR55.positiveExponent p)
    (houter : Subgroup.zpowers F.phi ⊓ (MulAut.conj : G →* MulAut G).range = ⊥)
    (hcenter : Subgroup.center G = ⊥) (hproper : C.levi J < ⊤) :
    Nonempty (CyclotomicMatchedPairRealization G chi.realization
      (CyclicAutomorphismAmbient.characterStabilizer chi)) := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 71_PUBLIC_TACTIC_ENTRY"
      (← IO.getStderr).flush

  let pair := E8OriginalCanonicalPrincipalFamilyR57.labelEquiv
    E UH UC UA Jcanon cover product partitions ⟨chi, hchi⟩
  have hlabel : familyIrr pair = chi := congrArg Subtype.val
    ((E8OriginalCanonicalPrincipalFamilyR57.labelEquiv
      E UH UC UA Jcanon cover product partitions).symm_apply_apply ⟨chi, hchi⟩)
  obtain ⟨pair', hlabel', htrace, fEta, hfEta⟩ :=
    E8OriginalCanonicalPrincipalFamilyR57.original_given_principal
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      B hprincipal (C.parabolic b (∅ : Finset I)) (MonoidHom.comp (linearCharacterRepresentation lam)
  (LeviSplit.projection (LeviGeometry.full (hg) b (∅ : Finset I) (Finset.empty_subset _)))) hHC chi hchi
  have hepair : pair' = pair :=
    (E8OriginalCanonicalPrincipalFamilyR57.original_family
      E UH UC UA Jcanon cover product partitions).2.1 (hlabel'.trans hlabel.symm)
  subst pair'
  have hdiag : pair.1 = pair.2 :=
    (E8OriginalCanonicalGeneratorR57.original_generator_fixed_iff
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      F.phi beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2 pair).mp
        (by intro g; rw [hlabel]; exact hchiFixed g)
  have hEta : ∀ g, chi g = familyCharacter (pair.1, pair.1) g := by
    intro g
    rw [← hlabel]
    exact congrArg (fun z => familyIrr z g) (Prod.ext rfl hdiag.symm)
  obtain ⟨horder, _, _, hweyl, hsquare, hfour⟩ :=
    E8FiveOriginalPrincipalPeriodR55.original_principal_period_data
      C (hBN) (hroot hstruct) (hproduct hstruct) F aRoot f hFrob hcard
      u hu pi hpi lam hζ hline hp hPhi hN weylAction hfaithful hactual
  have hpfield : orderOf (p : ZMod 5) = 4 := by
    have hcast : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) :=
      (ZMod.natCast_mod p 5).symm
    rcases hp with hp | hp
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (2 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
    · rw [hcast, hp]
      exact orderOf_eq_prime_pow (x := (3 : ZMod 5)) (p := 2) (n := 1)
        (by decide) (by decide)
  have hlam := (E8FiveOriginalTorusLowerR55.original_torus_actions
    pi hpi lam hζ hline p hp (F.phiLevi ∅)
    (CarterMovingLeviEquivR15.leviEquiv C (hBN) (hroot hstruct) u ∅ ∅ hu)
    hPhi hN).1
  have htwoOrder : 2 ∣ orderOf F.phi := dvd_trans (by decide : 2 ∣ 4) hfour
  let labels := CyclicPairSwapActionR20.action
    (PartitionJordanStringsR3.PartitionOf 5) F.phi htwoOrder
  have hequivariant := ambient_family_covariance F.phi htwoOrder (familyIrr)
    (E8OriginalCanonicalGeneratorR57.original_generator_swap
      E UH UC UA Jcanon cover product partitions q e hcover hproductTrace
      F.phi beta gamma a1 a2 hstable hJ hq hchart hfix1 hfix2)

  obtain ⟨hcusp, Xi, hext⟩ :=
    E8FiveOriginalTorusLowerR55.exists_original_torus_lower_extension
      C (hBN) (hroot hstruct) F u hu pi hpi lam hζ hline hp hPhi hN f horder hweyl
  let hirr := linearCharacterRepresentation_irreducible lam
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (CarterSourceFieldCharacterR15.representative_normalizes
      C (hBN) (hroot hstruct) J u hu)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJempty).normal
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 72_BEFORE_ONE_R18"
      (← IO.getStderr).flush
  have hreturn := CarterOriginalCoefficientRealizationR18.exists_original_coefficient_realization
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJempty u hu rho hirr hcusp Xi hext hB hpositive hwhole f horder hweyl hsquare
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 73_AFTER_ONE_R18"
      (← IO.getStderr).flush
  obtain ⟨pairData, _hfield⟩ := matched_from_original_return
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (u := u) (hu := hu) (lam := lam) (hB := hB)
    (hpositive := hpositive) (hBasis := hBasis) (hAbsolute := hAbsolute)
    (chi := chi) (Kalg := Kalg) (Dstar := Dstar) (L := L)
    (coordinates := coordinates) (sD := sD) (rootStar := rootStar)
    (rootCoroot := rootCoroot) (dualAction := dualAction)
    (hinput := hinput) (hpointOrder := hpointOrder)
    (Qroot := Qroot) (betaRoot := betaRoot) (hQroot := hQroot)
    (hrootPositive := hrootPositive) (coordinate := coordinate)
    (hinj := hinj) (hcoordinatePositive := hcoordinatePositive)
    (hcoverage := hcoverage) (hnatural := hnatural) (hpairing := hpairing)
    (hrootAction := hrootAction) (Xi := Xi) (hext := hext) (hcusp := hcusp)
    (f := f) (horder := horder) (hweyl := hweyl) (hpfield := hpfield)
    (hfour := hfour) (hlam := hlam) (fEta := fEta) (hfEta := hfEta)
    (hchiFixed := hchiFixed) (houter := houter) (hcenter := hcenter)
    (hproper := hproper) hreturn
  exact ⟨{
    ambient := CyclicAutomorphismAmbient.Ambient F.phi
    normal := CyclicAutomorphismAmbient.normal F.phi
    lower := CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)
    normalEquiv := (CyclicAutomorphismAmbient.normalEquiv F.phi).symm
    actionGroup := conjugationImage (CyclicAutomorphismAmbient.normal F.phi)
    pair := pairData
    action_image := equal_full_actor F.phi hfull labels
      (CyclicPairSwapActionR20.action_inl _ F.phi htwoOrder)
      (CyclicPairSwapActionR20.action_generator _ F.phi htwoOrder)
      (familyCharacter) hequivariant chi pair.1 hEta
  }⟩
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_GIVEN_STAGE 79_AFTER_FINAL_CONSTRUCTION"
      (← IO.getStderr).flush

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_GIVEN_STAGE 80_AFTER_PUBLIC_DECLARATION"
    (← IO.getStderr).flush

end Original
end Feit.E8OriginalGivenPrincipalMatchedR58
