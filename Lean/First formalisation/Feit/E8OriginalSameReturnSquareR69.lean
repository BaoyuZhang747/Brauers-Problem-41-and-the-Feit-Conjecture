import Feit.E8OriginalReturnDataMatchedR63
import Feit.E8WitnessSquareExtensionsR69

/-! The square family on the SAME original return W/T/Psi. This direct
proof-valued definition lets ordinary Lean infer the composed proposition.
It derives the tensor from the accepted original R63 application and derives
coefficient responses from the accepted original rational-response theorem.
No diagnostic tactic, copied tensor proof, different normalization witness,
or tensor/square/common-return outcome premise is introduced. The resulting
square family still needs the separate GIVEN-character unequal consumer. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalSameReturnSquareR69

local macro "e8TensorReturnPrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E8OriginalReturnDataMatchedR63
    `Feit.E8OriginalGivenPrincipalMatchedR58.tensor_from_return_data)).raw⟩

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


local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "hBN" => And.left (And.right (And.right (And.right (And.right hstruct))))
local notation "rho" => (linearCharacterRepresentation lam)
local notation "J" => (∅ : Finset I)
local notation "hJempty" => (Finset.empty_subset b.support)


variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})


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



variable
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (f : ℕ) (horder : orderOf F.phi = f) (hweyl : u ^ f = 1)
  (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
  (hlam : orderOf lam = 5)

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

section InverseInstances
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma
include hSimple hproduct htwo hunramified hequal hG1 hG2
  hpfield hfour hlam hQcrystal hQreduced hinput hpointOrder hQroot hrootPositive
  hinj hcoordinatePositive hcoverage hnatural hpairing hrootAction hBasis hAbsolute in
def original_square_extensions
    [hLowerNormal : ((CyclicLiftGeometryR14.lower F.phi (C.levi J)).subgroupOf
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))).Normal]
    [hRadicalNormal : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal]
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F J hJempty u hu rho r18Hirr Xi hext hB f horder hweyl)
    (T : Finset (X ⧸ C.rootSpan J))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho)
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)))
    (hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
      NonnegativeCombination T q)
    (A0 : T → Representation.IntertwiningMap
      (Representation.coind (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho))
      (Representation.coind (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho)))
    (param : T → ℚ)
    (hA : ∀ i : T,
      A0 i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho)
        (C.representative (chosenWeyl C (hBN) (hroot hstruct) (hg)
          (allBaseChoices C) J rho i (hTall i i.property))) ∧
      A0 i ≠ 0 ∧ 1 < param i ∧
      (A0 i).toLinearMap * (A0 i).toLinearMap =
        ((param i : ℂ) - 1) • (A0 i).toLinearMap +
          (param i : ℂ) • (1 : Module.End ℂ
            (Representation.coindV (C.parabolic b J).subtype (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJempty).disjoint ((hg).full b J hJempty).product rho))) ∧
      LinearIndependent ℂ ![(A0 i).toLinearMap, 1])
    (hodd : ∀ i j : T, ¬Even ((matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) i j) → param i = param j)
    (Q : (Module.End ℂ r18Space)ˣ) (tau : Equiv.Perm ↥T)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
      (hroot hstruct) (hg) F J hJempty u hu rho Xi hext W.extension.z)
    (haction : ∀ i : T,
      (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
        c • (tau i : X ⧸ C.rootSpan J)) ∧
      Q.val.comp ((A0 i).toLinearMap.comp Q.inv) = (A0 (tau i)).toLinearMap ∧
      param i = param (tau i))
    (hM : ∀ i j, (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) (tau i) (tau j) = (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin) i j)
    (hpar : ∀ i, param (tau i) = param i)
    (Psi : CoxeterHeckePresentationR2.Algebra r18Field (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
      (fun i : T => (param i : r18Field)) ≃ₐ[r18Field]
        Representation.IntertwiningMap (r18Induced) (r18Induced))
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator r18Field (matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin)
        (fun j : T => (param j : r18Field)) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2) :=
  let hirr := linearCharacterRepresentation_irreducible lam
  let K := r18Field
  let RK := r18Induced
  let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
  let E := W.extension.E
  let line := CyclicLiftQuotientR14.transportedLine F.phi
    (C.levi J) (C.representative u) (F.levi_map J) (r18Hn) f horder
    (F.fixes_representatives u)
    (CarterRepresentativeDefectR15.power_mem_levi C J u f hweyl)
  E8WitnessSquareExtensionsR69.square_extensions_of_witness hBasis hAbsolute
    M param W.extension.z RK Psi F.phi E W.extension.restriction
    (Response := fun gamma => CarterFiniteModelReturnWitnessR17.CoefficientResponse
      C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB f horder hweyl E gamma)
    (S := fun _ response => response.AC)
    (nu := fun _ response => line response.nu)
    (Allowed := fun gamma => ∀ x : K,
      (x : ℂ) ∈ characterField (Representation.character (linearCharacterRepresentation lam)) → gamma x = x)
    (fun gamma hfield =>
      Exists.imp (fun response h => h.2)
        (CarterFiniteModelRationalReturnR18.exists_rational_response
          C hstruct hroot hlevi F J hJempty u hu rho hirr Xi hext hB
          f horder hweyl W
          (fun i : T => ⟨i.val, hTall i i.property, hrays i i.property⟩)
          M param Psi hPsi gamma hfield))
    (fun _ response => response.ambient_return)
    (
    e8TensorReturnPrivate
    (C := C) (hstruct := hstruct) (hroot := hroot) (hlevi := hlevi)
    (hproduct := hproduct) (htwo := htwo) (hunramified := hunramified)
    (hequal := hequal) (hG1 := hG1) (hG2 := hG2)
    (F := F) (u := u) (hu := hu) (lam := lam) (hB := hB)
    (Kalg := Kalg) (Dstar := Dstar) (L := L)
    (coordinates := coordinates) (sD := sD) (rootStar := rootStar)
    (rootCoroot := rootCoroot) (dualAction := dualAction)
    (hinput := hinput) (hpointOrder := hpointOrder)
    (Qroot := Qroot) (betaRoot := betaRoot) (hQroot := hQroot)
    (hrootPositive := hrootPositive) (coordinate := coordinate)
    (hinj := hinj) (hcoordinatePositive := hcoordinatePositive)
    (hcoverage := hcoverage) (hnatural := hnatural) (hpairing := hpairing)
    (hrootAction := hrootAction) (Xi := Xi) (hext := hext)
    (f := f) (horder := horder) (hweyl := hweyl) (hpfield := hpfield)
    (hfour := hfour) (hlam := hlam)
    (hLowerNormal := hLowerNormal) (hRadicalNormal := hRadicalNormal)
    W T hTall hlin hrays hgen A0 param hA hodd Q tau hQ haction hM hpar Psi hPsi)

end InverseInstances
end Feit.E8OriginalSameReturnSquareR69
