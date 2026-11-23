import Feit.AxiomGate
import Feit.E8OriginalSameReturnOrdinaryR69

/-! Fresh complete original ordinary-selection contract. Independent explicit
original91 domains and literal R54 ordinary result; four rigid I/X/Y/k levels.
The original common family is reused at Type0 on SAME91/18 arguments.
The exact local hselected proof value is inspected with one bounded raw scan;
no imported VALUE is unfolded. Actual selected-character/final actor joins
remain separate. Stored shape and provider checks remain fail-closed. -/
noncomputable section
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E8OriginalSameReturnOrdinaryOwnR69
universe uI uX uY uk
open Representation CoxeterHeckePresentationR2 RationalHeckeCornerR2
open MatrixComponentRangeR14 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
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


section InverseInstances
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma
private def expectedResult
  {G : Type} {I : Type uI} {X : Type uX} {Y : Type uY} [Group G] [Fintype G] [Fintype I]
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
  {k : Type uk} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)
  (u : D.W) (hu : C.imageSimple u (∅ : Finset I) = ∅)
  (lam : C.levi (∅ : Finset I) →* ℂˣ)
  (hB : BrauerRealisationInput
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (Kalg : Type) [Field Kalg]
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
  [hQcrystal : Qroot.IsCrystallographic]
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
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)) (Fin 1 → ℂ))
  (hext : ∀ l : C.levi (∅ : Finset I),
    Xi (lowerHom F.phi (C.levi (∅ : Finset I)) (C.representative u) l) = (linearCharacterRepresentation lam) l)
  (f : ℕ) (horder : orderOf F.phi = f) (hweyl : u ^ f = 1)
  (hpfield : orderOf (p : ZMod 5) = 4) (hfour : 4 ∣ orderOf F.phi)
  (hlam : orderOf lam = 5)
    [hLowerNormal : ((CyclicLiftGeometryR14.lower F.phi (C.levi (∅ : Finset I))).subgroupOf
      (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u))).Normal]
    [hRadicalNormal : ((C.radical b (∅ : Finset I)).subgroupOf (C.parabolic b (∅ : Finset I))).Normal]
    (W : CarterExtremeFamilyReturnR18.FamilyReturn
      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) (linearCharacterRepresentation_irreducible lam) Xi hext hB f horder hweyl)
    (T : Finset (X ⧸ C.rootSpan (∅ : Finset I)))
    (hTall : ∀ q ∈ T, q ∈ relativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam))
    (hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan (∅ : Finset I))))
    (hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam)) q)
    (hgen : ∀ q ∈ positiveRelativeGamma C ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam),
      NonnegativeCombination T q)
    (A0 : T → Representation.IntertwiningMap
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam)))
      (Representation.coind (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam))))
    (param : T → ℚ)
    (hA : ∀ i : T,
      A0 i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b (∅ : Finset I))
        (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam))
        (C.representative (chosenWeyl C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi))
          (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) i (hTall i i.property))) ∧
      A0 i ≠ 0 ∧ 1 < param i ∧
      (A0 i).toLinearMap * (A0 i).toLinearMap =
        ((param i : ℂ) - 1) • (A0 i).toLinearMap +
          (param i : ℂ) • (1 : Module.End ℂ
            (Representation.coindV (C.parabolic b (∅ : Finset I)).subtype (inflate (C.parabolic b (∅ : Finset I)) (C.levi (∅ : Finset I)) (C.radical b (∅ : Finset I))
        le_sup_left le_sup_right (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).disjoint (((original_geometry C hstruct hroot hlevi)).full b (∅ : Finset I) (Finset.empty_subset b.support)).product (linearCharacterRepresentation lam)))) ∧
      LinearIndependent ℂ ![(A0 i).toLinearMap, 1])
    (hodd : ∀ i j : T, ¬Even ((matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) i j) → param i = param j)
    (Q : (Module.End ℂ (standardInducedSpace C (standardGeometry C (original_geometry C hstruct hroot hlevi)) (∅ : Finset I) (Finset.empty_subset b.support) (linearCharacterRepresentation lam)))ˣ) (tau : Equiv.Perm ↥T)
    (hQ : Q.val = CarterOriginalCorrectedPeriodR16.corrected C ((And.left (And.right (And.right (And.right (And.right hstruct))))))
      (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) Xi hext W.extension.z)
    (haction : ∀ i : T,
      (∃ c : ℚ, 0 < c ∧ relativeEquiv C (∅ : Finset I) u hu (i : X ⧸ C.rootSpan (∅ : Finset I)) =
        c • (tau i : X ⧸ C.rootSpan (∅ : Finset I))) ∧
      Q.val.comp ((A0 i).toLinearMap.comp Q.inv) = (A0 (tau i)).toLinearMap ∧
      param i = param (tau i))
    (hM : ∀ i j, (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) (tau i) (tau j) = (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin) i j)
    (hpar : ∀ i, param (tau i) = param i)
    (Psi : CoxeterHeckePresentationR2.Algebra (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)) (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin)
      (fun i : T => (param i : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))) ≃ₐ[(FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB))]
        Representation.IntertwiningMap ((Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))) ((Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))))
    (hPsi : ∀ i : T,
      (Psi (CoxeterHeckePresentationR2.generator (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)) (matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin)
        (fun j : T => (param j : (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB)))) i)).toLinearMap =
        (W.normalizations.data ⟨i.val, hTall i i.property, hrays i i.property⟩).2.2.2) : Prop :=
    let hirr := linearCharacterRepresentation_irreducible lam
    let FM := CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB
    let K := (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB))
    let RK := (Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))
    let rhoC := Representation.coind (C.parabolic b (∅ : Finset I)).subtype
      (MonoidHom.comp (linearCharacterRepresentation lam)
        (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi)
          b (∅ : Finset I) (Finset.empty_subset b.support))))
    let CP := (Representation.coindV (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))
    let M := matrix C ((And.left (And.right (And.right (And.right (And.right hstruct)))))) (hroot hstruct) ((original_geometry C hstruct hroot hlevi)) (allBaseChoices C) (∅ : Finset I) (linearCharacterRepresentation lam) T hTall hlin
    let E := W.extension.E
    let U := CarterFiniteModelGeneratorConjugacyR18.generatorUnit
      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) hirr Xi hext hB f horder hweyl W.extension
    let alphaH := HeckeRationalActionRecognitionR18.rationalEquiv K M param RK Psi
    let line := CyclicLiftQuotientR14.transportedLine F.phi
      (C.levi (∅ : Finset I)) (C.representative u) (F.levi_map (∅ : Finset I)) ((CarterSourceFieldCharacterR15.representative_normalizes C (And.left (And.right (And.right (And.right (And.right hstruct))))) (hroot hstruct) (∅ : Finset I) u hu)) f horder
      (F.fixes_representatives u)
      (CarterRepresentativeDefectR15.power_mem_levi C (∅ : Finset I) u f hweyl)
    let s := W.extension.z
    let Response := fun gamma : K ≃+* K =>
      CarterFiniteModelReturnWitnessR17.CoefficientResponse
        C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) hirr Xi hext hB
        f horder hweyl E gamma
    let S := fun (gamma : K ≃+* K) (response : Response gamma) => response.AC
    let nu := fun (gamma : K ≃+* K) (response : Response gamma) => line response.nu
    let Allowed := fun gamma : K ≃+* K =>
      ∀ x : K, (x : ℂ) ∈ characterField (Representation.character (linearCharacterRepresentation lam)) → gamma x = x
    let Common : ∀ {Vτ : Type} [AddCommGroup Vτ] [Module K Vτ]
        [FiniteDimensional K Vτ],
        Representation K (CyclicAutomorphismAmbient.Ambient (F.phi ^ 2)) Vτ → Prop :=
      fun {Vτ} _ _ _ R =>
        letI : Algebra K cyclotomicClosure :=
          (IntermediateField.inclusion (FiniteCyclotomicRealisation.field_le_closure FM)).toAlgebra
        ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
          FixesFieldInCyclotomicClosure (characterField (Representation.character (linearCharacterRepresentation lam))) sigma →
          Nonempty (CyclotomicCommonReturn (CyclicAutomorphismAmbient.normal (F.phi ^ 2))
            ((CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)).comap
              (CyclicSquareAmbientR19.inclusion F.phi))
            (RepresentationHomBaseChangeR2.coordinates
              (IntegralReduction.baseChange (k := cyclotomicClosure) R))
            (RepresentationHomBaseChangeR2.coordinates
              (IntegralReduction.baseChange (k := cyclotomicClosure)
                (FM.representation.comp ((CyclicSquareAmbientR19.inclusion F.phi).subgroupComap
                  (CyclicLiftQuotientR14.carrier F.phi (C.levi (∅ : Finset I)) (C.representative u)))))) sigma)
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
    let genUnit := Representation.asGroupHom E (generatorElement F.phi)
    RationalA4TensorActionR19.Holds s hs RK alphaT genUnit ∧
    (4 ∣ orderOf F.phi →
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET RK alphaT
        ∃ j0 : ∀ k, pn k,
        ∀ (eta : Irr G) (fEta : IntertwiningMap eta.realization.representation rhoC),
          fEta ≠ 0 →
          E8FiveOrdinarySquareRangeR54.OrdinaryRangeSquare pn (eH.trans ET) RK alphaH j0 (F.phi ^ 2)
            (fun {Vτ} _ _ _ tau R =>
              ∃ k, ∃ t : Representation.Equiv tau
                (rationalImage pn ET RK alphaT k (j0 k)).range.toRepresentation,
              ∃ B : (Matrix (pn k) (pn k) K)ˣ,
              ∃ b : Matrix (pn k) (pn k) ℚ,
                B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
                (∀ x, (t (R (generatorElement (F.phi ^ 2)) x) : CP) =
                  (genUnit ^ 2).val (component pn RK Phi k B.inv (t x : CP))) ∧
                (∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : Vτ ≃ₛₗ[sigma.toRingHom] Vτ,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      RK alphaT sigma (S sigma response) ∧
                    (∀ x, (t (U x) : CP) = S sigma response (t x : CP)) ∧
                    ∀ a x, U (R a x) =
                      (CyclicSquareAmbientR19.restrictedCharacter F.phi (nu sigma response)
                        (QuotientGroup.mk' (normal (F.phi ^ 2)) a) : K) •
                        R a (U x)) ∧ Common R) eta)

end InverseInstances

run_cmd do
  liftTermElabM do
    let target := `Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family
    let info ← getConstInfo target
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "Original common export must be an ordinary proof-valued definition"
    let some value := info.value? (allowOpaque := true) | throwError "Missing common VALUE"
    if info.isUnsafe || info.isPartial then throwError "Unsafe or partial common export"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean common TYPE/VALUE"
    unless (← isProp info.type) do throwError "Common TYPE is not Prop"
    logInfo m!"FEIT_SELECTED_FLAGS typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_SELECTED_LEVELS {info.levelParams}"
    logInfo m!"FEIT_SELECTED_TYPE {info.type}"
    withOptions (fun o => o.setBool `pp.proofs true) do
      logInfo m!"FEIT_SELECTED_BODY {value}"
    logInfo m!"FEIT_SELECTED_AXIOMS {← Lean.collectAxioms target}"

feit_assert_module_axioms Feit.E8OriginalSameReturnOrdinaryR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family
feit_report_type Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family
    let expectedInfo ← getConstInfo ``expectedResult
    let some expectedValue := expectedInfo.value? (allowOpaque := true)
      | throwError "Missing independently reconstructed result"
    for e in #[expectedInfo.type,expectedValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean independent expected contract"
    unless info.levelParams.length == 4 && expectedInfo.levelParams.length == 4 do
      throwError "Expected four independent original domain universes; ordinary constituents Type0"
    let semanticActual ← forallTelescope info.type fun xs _ => do
      unless xs.size == 91 do throwError "Original common domain count differs from91"
      let mut levels : Array Name := #[]
      for name in #[`I,`X,`Y,`k] do
        let mut found : Array Name := #[]
        for x in xs do
          let d ← getFVarLocalDecl x
          if d.userName == name then
            match d.type with
            | .sort (.succ (.param n)) => found := found.push n
            | _ => throwError "Original universe domain is not an independent Type parameter"
        unless found.size == 1 do throwError "Missing or duplicate universe domain"
        levels := levels.push found[0]!
      pure levels
    let expectedNames : Array Name := #[`uI,`uX,`uY,`uk]
    let mut used : Array Name := #[]
    for n in semanticActual do
      unless info.levelParams.contains n && !used.contains n do
        throwError "Original universe map is not a bijection"
      used := used.push n
    let mut levelArguments : List Level := []
    for n in expectedInfo.levelParams do
      let mut found : Array Name := #[]
      for i in [:expectedNames.size] do
        if expectedNames[i]! == n then found := found.push semanticActual[i]!
      unless found.size == 1 do throwError "Unexpected independent expected universe"
      levelArguments := levelArguments ++ [.param found[0]!]
    let expectedConstant := mkConst ``expectedResult levelArguments
    let expectedType ← inferType expectedConstant
    forallTelescope expectedType fun xs _ => do
      unless xs.size == 91 do throwError "Independent expected input count differs from91"
      let expected ← mkForallFVars xs (mkAppN expectedConstant xs)
      unless (← isDefEq info.type expected) do throwError "Complete original ordinary-selection TYPE differs"
      let expected ← instantiateMVars expected
      let actual ← instantiateMVars info.type
      unless (← isProp expected) do throwError "Expected common contract is not Prop"
      for e in #[expected,actual] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean post-conversion complete TYPE"
      logInfo m!"FEIT_COMPLETE_TYPE_PASS domains=91 rigidUniverseBijection={semanticActual} expected={expectedNames} ordinaryConstituentLevel=0"
    forallTelescope info.type fun xs conclusion => do
      let payload : Array Name := #[`W,`T,`hTall,`hlin,`hrays,`hgen,`A0,`param,`hA,`hodd,`Q,`tau,`hQ,`haction,`hM,`hpar,`Psi,`hPsi]
      let mut names : Array Name := #[]
      for x in xs do
        let d ← getFVarLocalDecl x
        names := names.push d.userName
        if #[`hTensor,`hSquare,`hCommon,`hCommonReturn,`hselected,`hOrdinary,`hConclusion].contains d.userName then
          throwError "Unexpected outcome input"
        logInfo m!"FEIT_ORIGINAL_DOMAIN {names.size-1} {d.userName} {repr d.binderInfo}: {d.type}"
      for i in [:18] do
        unless names[73+i]! == payload[i]! do throwError "Ordered original18 payload differs"
      logInfo m!"FEIT_ORIGINAL_RESULT {conclusion}"
      logInfo m!"FEIT_ORIGINAL_PAYLOAD_PASS total=91 payload=18 names={payload}"

run_cmd do
  liftTermElabM do
    let common := Lean.mkPrivateNameCore `Feit.E8FiveOrdinarySquareRangeR54
      `Feit.E8FiveOrdinarySquareRangeR54.tensor_ordinary_from_actual_selection
    let square := `Feit.E8OriginalSameReturnCommonR69.original_common_returns
    for target in #[common,square] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true) | throwError "Missing cached VALUE"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial cached provider"
      for e in #[info.type,value] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Unclean cached provider"
      unless (← isProp info.type) do throwError "Cached provider is not a proposition"
      let axioms ← Lean.collectAxioms target
      for a in axioms do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
          throwError "Nonstandard cached axiom"
      logInfo m!"FEIT_CACHED_FLAGS {target} all10False=true safe=true partial=false"
      logInfo m!"FEIT_CACHED_TYPE {target}: {info.type}"
      logInfo m!"FEIT_CACHED_LEVELS {target}: {info.levelParams}"
      logInfo m!"FEIT_CACHED_AXIOMS {target}: {axioms}"
    let commonInfo ← getConstInfo common
    let commonNames ← forallTelescope commonInfo.type fun xs _ => xs.mapM fun x => do
      pure (← getFVarLocalDecl x).userName
    let squareArity ← forallTelescope (← getConstInfo square).type fun xs _ => pure xs.size
    unless squareArity == 91 do throwError "Cached original common arity changed"
    let some stored := (← getConstInfo `Feit.E8OriginalSameReturnOrdinaryR69.original_ordinary_square_family).value? (allowOpaque := true)
      | throwError "Missing stored common VALUE"
    lambdaLetTelescope stored fun context body => do
      let root := body.consumeMData
      unless root.isAppOfArity common commonNames.size do throwError "Not the complete cached ordinary root"
      let args := root.getAppArgs
      let indexOf (name : Name) : MetaM Nat := do
        let mut found : Array Nat := #[]
        for i in [:commonNames.size] do
          if commonNames[i]! == name then found := found.push i
        unless found.size == 1 do throwError "Missing/duplicate cached ordinary binder {name}"
        pure found[0]!
      let squareCall := args[← indexOf `hTensor]!.consumeMData
      unless squareCall.isAppOfArity square squareArity do throwError "Not the exact original common application"
      match squareCall.getAppFn with
      | .const _ actualLevels =>
        let parentInfo ← getConstInfo square
        unless actualLevels.length == parentInfo.levelParams.length do
          throwError "Original common universe application arity differs"
        let mut count : Nat := 0
        for i in [:parentInfo.levelParams.length] do
          if parentInfo.levelParams[i]! == `uConstituent then
            unless actualLevels[i]!.normalize.isZero do
              throwError "Ordinary caller did not specialize common constituents to Type0"
            count := count+1
        unless count == 1 do throwError "Missing unique independent common constituent universe"
        logInfo m!"FEIT_COMMON_CONSTITUENT_TYPE0_PASS actualLevels={actualLevels}"
      | _ => throwError "Original common application is not a constant"
      let mut originals : Array Expr := #[]
      for x in context do
        unless (← getFVarLocalDecl x).isLet (allowNondep := true) do originals := originals.push x
      unless originals.size == 91 do throwError "Stored original binder count differs"
      let squareArgs := squareCall.getAppArgs
      for i in [:91] do
        unless (← isDefEq squareArgs[i]! originals[i]!) do
          throwError "Original square application changed input at {i}"
      for (providerName,localName) in #[(`mat,`M),(`param,`param),(`s,`s),(`rho0,`RK),(`rhoC,`rhoC),(`alphaH,`alphaH),(`E,`E),(`Response,`Response),(`S,`S),(`nu,`nu),(`Allowed,`Allowed),(`Common,`Common)] do
        let mut found : Array Expr := #[]
        for x in context do
          if (← getFVarLocalDecl x).userName == localName then found := found.push x
        unless found.size == 1 do throwError "Missing/duplicate original coefficient context"
        unless (← isDefEq args[← indexOf providerName]! found[0]!) do
          throwError "Ordinary provider changed coefficient context {providerName}"
      let callbackUse := args[← indexOf `hselected]!.consumeMData
      let callback ← if callbackUse.isFVar then do
        let d ← getFVarLocalDecl callbackUse
        unless d.userName == `hselected && d.isLet (allowNondep := true) do
          throwError "Selection callback is not the exact locally constructed proof let"
        let some v := d.value? (allowNondep := true)
          | throwError "Missing stored local selection callback VALUE"
        pure v
      else pure callbackUse
      unless (← isDefEq (← inferType callback) (← inferType callbackUse)) do
        throwError "Stored local callback TYPE changed"
      logInfo m!"FEIT_CALLBACK_TYPE {← inferType callbackUse}"
      let required : Array Name := #[`Feit.CarterFiniteModelRationalConstituentR19.existsUnique_rational_constituent]
      let mut pending := [callback]
      let mut visited : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      let mut count : Nat := 0
      for _ in [:65536] do
        if found.size == required.size then break
        match pending with
        | [] => break
        | e :: rest =>
          pending := rest
          count := count+1
          let key : ExprStructEq := ⟨e⟩
          if visited.contains key then continue
          visited := visited.insert key
          for provider in required do
            if e.isConstOf provider && !found.contains provider then found := found.push provider
          match e with
          | .app f a => pending := f :: a :: pending
          | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
          | .letE _ t v b _ => pending := v :: b :: t :: pending
          | .mdata _ b | .proj _ _ b => pending := b :: pending
          | _ => pure ()
      for provider in required do
        unless found.contains provider do throwError "Callback provider absent or cut {provider}"
      withOptions (fun o => o.setBool `pp.proofs true) do
        logInfo m!"FEIT_ORDINARY_APPLICATION {root}"
        logInfo m!"FEIT_SAME_COMMON_APPLICATION {squareCall}"
        logInfo m!"FEIT_DERIVED_CALLBACK {callback}"
      logInfo m!"FEIT_APPLICATION_PASS ordinaryArity={commonNames.size} commonArity=91 sameOriginalInputs=91 samePayload=18 coefficientContexts=12 callbackProviders={found} rawPops={count} cap=65536 noImportedBodyExpansion=true"

run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Feit.E8OriginalSameReturnOrdinaryR69 | throwError "Missing common module"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing common inventory"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    let some value := info.value? (allowOpaque := true) | throwError "Missing mandatory inventory VALUE"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE"
    logInfo m!"FEIT_INVENTORY {target} all10False=true safe=true partial=false"
  logInfo m!"FEIT_UNFILTERED_INVENTORY count={data.constNames.size}"

end Feit.Resume69E8OriginalSameReturnOrdinaryOwnR69
