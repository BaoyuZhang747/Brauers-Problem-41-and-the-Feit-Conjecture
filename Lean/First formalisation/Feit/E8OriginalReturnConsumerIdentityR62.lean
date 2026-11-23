import Feit.E8OriginalGivenPrincipalMatchedCoreR60
import Feit.E8GivenDeclarationPhaseProbeR61

/-! Diagnostic identity only. Retain the authored original consumer input context
and complete hreturn binder, but assume the result solely for C -> C.
This does not prove or replace the E8 consumer or public conclusion. -/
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
/-- Diagnostic C -> C only; the original consumer proof is absent. -/
@[feit_e8_r61_after_typechecking]
private theorem consumer_context_identity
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
    (∃ pairData : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pairData.alpha.field = characterField (Representation.character (linearCharacterRepresentation lam))) →
    (∃ pairData : CyclotomicMatchedPairData (CyclicAutomorphismAmbient.normal F.phi)
      (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u))
      (chi.realization.pullbackOfEquiv (CyclicAutomorphismAmbient.normalEquiv F.phi).symm)
      (conjugationImage (CyclicAutomorphismAmbient.normal F.phi)),
      pairData.alpha.field = characterField (Representation.character (linearCharacterRepresentation lam))) := fun h => h

feit_e8_r61_before_section_end

end ReturnConsumer

feit_e8_r61_after_section_end

end Original
end Feit.E8OriginalGivenPrincipalMatchedR58
