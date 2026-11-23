import Feit.AxiomGate
import Feit.E8OriginalSameReturnSquareR69

/-! Fresh full-result audit of the SAME original W/T/Psi square family.
The failed R66 source is a textual result donor only, not an accepted theorem.
The expected proposition is reconstructed in the literal original context and
checked against the accepted R54 contract specialized to the original maps.
Original tensor and rational response production are mandatory stored providers.
This does not certify the later GIVEN-character unequal/full-actor consumer. -/
noncomputable section
open Lean Meta Elab Command
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option Elab.async false
set_option maxHeartbeats 200000
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69E8OriginalSameReturnSquareOwnR69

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
  {G : Type} {I X Y : Type*} [Group G] [Fintype G] [Fintype I]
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
    let K := (FiniteCyclotomicRealisation.field (CyclicLiftFiniteCyclotomicModelR16.model F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB))
    let RK := (Representation.coind (Subgroup.subtype (C.parabolic b (∅ : Finset I))) (MonoidHom.comp (CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB) (LeviSplit.projection (LeviGeometry.full (original_geometry C hstruct hroot hlevi) b (∅ : Finset I) (Finset.empty_subset b.support)))))
    let CP := CarterOriginalCoefficientPeriodR16.space C ((original_geometry C hstruct hroot hlevi)) (∅ : Finset I) (Finset.empty_subset b.support) ((CyclicLiftFiniteCyclotomicModelR16.lower F.phi (C.levi (∅ : Finset I)) (C.representative u) (linearCharacterRepresentation lam) Xi hext (linearCharacterRepresentation_irreducible lam) hB))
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
      ∃ hs : s ≠ 0,
      ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ M param ≃ₐ[ℚ]
          (CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ⊗[ℚ]
            CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2)),
      (∀ i, param i = s ^ 2) ∧
      let alphaT :=
        (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans alphaH
      RationalA4TensorActionR19.Holds s hs (RK) alphaT U ∧
      (4 ∣ orderOf F.phi →
      ∃ (m : ℕ) (d₀ : Fin m → ℕ), (∀ i, NeZero (d₀ i)) ∧
        ∃ eA : CoxeterHeckePresentationR2.TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
            ∀ i, Matrix (Fin (d₀ i)) (Fin (d₀ i)) ℚ,
          let n := fun i => Fin (d₀ i)
          let pn := fun k : Fin m × Fin m => n k.1 × n k.2
          let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
          let Phi := RationalHeckeCornerR2.matrixDecomposition pn ET (RK) alphaT
          ∃ j0 : ∀ k, pn k,
          ∀ {Vτ : Type*} [AddCommGroup Vτ] [Module K Vτ]
            (τ : Representation K G Vτ) [Representation.IsIrreducible τ]
            (intertwiner : Representation.IntertwiningMap τ (RK)), intertwiner ≠ 0 →
          ∃ k, ∃ t : Representation.Equiv τ
              (RationalHeckeCornerR2.rationalImage pn ET (RK) alphaT k (j0 k)).range.toRepresentation,
            ∃ B : (Matrix (pn k) (pn k) K)ˣ,
              ∃ b₀ : Matrix (pn k) (pn k) ℚ,
                B.val = b₀.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
                ∃ R : Representation K (CyclicAutomorphismAmbient.Ambient (F.phi ^ 2)) Vτ,
                  Representation.IsIrreducible R ∧
                  (∀ g, R (SemidirectProduct.inl g) = τ g) ∧
                  (∀ x, ((t (R (CyclicAutomorphismRepresentationR14.generatorElement (F.phi ^ 2)) x)).val : CP) =
                    (U ^ 2).val (MatrixComponentRangeR14.component pn (RK) Phi k B.inv ((t x).val : CP))) ∧
                  ∀ (γ : K ≃+* K)
                    (hfield : ∀ x : K, (x : ℂ) ∈ characterField (Representation.character (linearCharacterRepresentation lam)) → γ x = x),
                    ∃ response : CarterFiniteModelReturnWitnessR17.CoefficientResponse
                      C hstruct hroot hlevi F (∅ : Finset I) (Finset.empty_subset b.support) u hu (linearCharacterRepresentation lam) hirr Xi hext hB
                      f horder hweyl E γ,
                    ∃ Sτ : LinearEquiv (σ' := γ.symm.toRingHom) γ.toRingHom Vτ Vτ,
                      RationalHeckeSemilinearR2.FixesRationalAction (RK) alphaT γ response.AC ∧
                      (∀ x, ((t (Sτ x)).val : CP) = response.AC ((t x).val : CP)) ∧
                      ∀ a x, Sτ (R a x) =
                        (CyclicSquareAmbientR19.restrictedCharacter F.phi (line response.nu)
                          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal (F.phi ^ 2)) a) : K) •
                            R a (Sτ x))
end InverseInstances

run_cmd do
  liftTermElabM do
    let target := `Feit.E8OriginalSameReturnSquareR69.original_square_extensions
    let info ← getConstInfo target
    unless (match info with | .defnInfo _ => true | _ => false) do
      throwError "Original export must be an ordinary proof-valued definition"
    let some value := info.value? (allowOpaque := true)
      | throwError "Original export has no stored VALUE"
    unless !info.isUnsafe && !info.isPartial do
      throwError "Original export is unsafe or partial"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Original stored TYPE/VALUE is not closed and clean"
    unless (← isProp info.type) do throwError "Original export TYPE is not Prop"
    logInfo m!"FEIT_FLAGS {target}: typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} typeLoose={info.type.hasLooseBVars} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar} valueLoose={value.hasLooseBVars}"
    logInfo m!"FEIT_SELECTED_LEVELS {target}: {info.levelParams}"
    logInfo m!"FEIT_SELECTED_TYPE {target}: {info.type}"
    withOptions (fun o => o.setBool `pp.proofs true) do
      logInfo m!"FEIT_SELECTED_BODY {target}: {value}"
    logInfo m!"FEIT_SELECTED_AXIOMS {target}: {← Lean.collectAxioms target}"

feit_assert_module_axioms Feit.E8OriginalSameReturnSquareR69
feit_assert_no_direct_conclusion_hypothesis Feit.E8OriginalSameReturnSquareR69.original_square_extensions
feit_report_type Feit.E8OriginalSameReturnSquareR69.original_square_extensions

run_cmd do
  liftTermElabM do
    let info ← getConstInfo `Feit.E8OriginalSameReturnSquareR69.original_square_extensions
    let expectedInfo ← getConstInfo ``expectedResult
    let some expectedValue := expectedInfo.value? (allowOpaque := true)
      | throwError "Reconstructed contract has no stored definition"
    for e in #[expectedInfo.type,expectedValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Stored expected contract is not closed and clean"
    let expectedConstant ← mkConstWithFreshMVarLevels ``expectedResult
    let expectedType ← inferType expectedConstant
    forallTelescope expectedType fun parameters _ => do
      let expected ← mkForallFVars parameters (mkAppN expectedConstant parameters)
      unless (← isDefEq info.type expected) do
        throwError "Actual inferred TYPE differs from the complete original square-family contract"
      let expected ← instantiateMVars expected
      let actual ← instantiateMVars info.type
      let expectedSort ← inferType expected
      unless (← isDefEq expectedSort (mkSort .zero)) do
        throwError "Reconstructed original result is not Prop"
      for e in #[expected,actual,(← instantiateMVars expectedSort)] do
        if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
          throwError "Post-conversion expected/actual proposition is not closed and clean"
      logInfo m!"FEIT_COMPLETE_ORIGINAL_TYPE_PASS inputs={parameters.size} originalWTPsi=true literalSquareFamily=true noOutcomeInput=true"
    forallTelescope info.type fun parameters conclusion => do
      let payload : Array Name := #[`W,`T,`hTall,`hlin,`hrays,`hgen,`A0,`param,`hA,`hodd,`Q,`tau,`hQ,`haction,`hM,`hpar,`Psi,`hPsi]
      unless parameters.size ≥ payload.size do throwError "Original payload missing"
      let mut names : Array Name := #[]
      for x in parameters do
        let d ← getFVarLocalDecl x
        names := names.push d.userName
        if #[`hTensor,`hTensorWitness,`hSquare,`hCommonReturn,`hConclusion,`hresponse,`hreturnE].contains d.userName then
          throwError "Unexpected original outcome premise {d.userName}"
        logInfo m!"FEIT_ORIGINAL_DOMAIN index={names.size-1} name={d.userName} binderInfo={repr d.binderInfo}: {d.type}"
      for i in [:payload.size] do
        unless names[parameters.size-payload.size+i]! == payload[i]! do
          throwError "Ordered original18 payload changed at {i}"
      logInfo m!"FEIT_ORIGINAL_RESULT {conclusion}"
      logInfo m!"FEIT_ORIGINAL_PAYLOAD_PASS count=18 total={parameters.size} names={payload}"

-- Exact root bridge and slot26 tensor call, with no imported-body expansion.
-- Only the response proof in slot24 is searched within65536 raw nodes.
-- Every original payload is checked in the same lambda/let local context.
run_cmd do
  liftTermElabM do
    let tensor := Lean.mkPrivateNameCore `Feit.E8OriginalReturnDataMatchedR63
      `Feit.E8OriginalGivenPrincipalMatchedR58.tensor_from_return_data
    let bridge := `Feit.E8WitnessSquareExtensionsR69.square_extensions_of_witness
    let response := `Feit.CarterFiniteModelRationalReturnR18.exists_rational_response
    let tensorInfo ← getConstInfo tensor
    unless (match tensorInfo with | .thmInfo _ => true | _ => false) do
      throwError "Cached original tensor must be an ordinary theorem"
    if tensorInfo.isUnsafe || tensorInfo.isPartial then
      throwError "Cached original tensor is unsafe/partial"
    let some tensorValue := tensorInfo.value? (allowOpaque := true)
      | throwError "Cached original tensor has no stored VALUE"
    for e in #[tensorInfo.type,tensorValue] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Cached original tensor TYPE/VALUE is not closed and clean"
    unless (← isProp tensorInfo.type) do throwError "Cached original tensor TYPE is not Prop"
    let tensorAxioms ← Lean.collectAxioms tensor
    for dependency in tensorAxioms do
      unless dependency == ``propext || dependency == ``Classical.choice || dependency == ``Quot.sound do
        throwError "Nonstandard cached original tensor axiom {dependency}"
    logInfo m!"FEIT_CACHED_TENSOR_FLAGS typeSorry={tensorInfo.type.hasSorry} typeSynthetic={tensorInfo.type.hasSyntheticSorry} typeMVar={tensorInfo.type.hasMVar} typeFVar={tensorInfo.type.hasFVar} typeLoose={tensorInfo.type.hasLooseBVars} valueSorry={tensorValue.hasSorry} valueSynthetic={tensorValue.hasSyntheticSorry} valueMVar={tensorValue.hasMVar} valueFVar={tensorValue.hasFVar} valueLoose={tensorValue.hasLooseBVars}"
    logInfo m!"FEIT_CACHED_TENSOR_AXIOMS {tensor}: {tensorAxioms}"
    let tensorArity ← forallTelescope tensorInfo.type fun xs _ => pure xs.size
    logInfo m!"FEIT_CACHED_TENSOR_LEVELS {tensor}: {tensorInfo.levelParams}"
    logInfo m!"FEIT_CACHED_TENSOR_TYPE {tensor}: {tensorInfo.type}"
    let some stored := (← getConstInfo `Feit.E8OriginalSameReturnSquareR69.original_square_extensions).value? (allowOpaque := true)
      | throwError "Missing original stored VALUE"
    lambdaLetTelescope stored fun context body => do
      let payload : Array Name := #[`W,`T,`hTall,`hlin,`hrays,`hgen,`A0,`param,`hA,`hodd,`Q,`tau,`hQ,`haction,`hM,`hpar,`Psi,`hPsi]
      let mut actualPayload : Array Expr := #[]
      for n in payload do
        let mut found : Array Expr := #[]
        for x in context do
          let d ← getFVarLocalDecl x
          if d.userName == n && !d.isLet then found := found.push x
        unless found.size == 1 do throwError "Missing or duplicate stored input {n}"
        actualPayload := actualPayload.push found[0]!
      let bridgeCall := body.consumeMData
      unless bridgeCall.isAppOfArity bridge 27 do
        throwError "Stored original root is not the exact27-argument bridge"
      let bridgeArgs := bridgeCall.getAppArgs
      let tensorCall := bridgeArgs[26]!.consumeMData
      unless tensorCall.isAppOfArity tensor tensorArity do
        throwError "Bridge slot26 is not the complete original R63 tensor application"
      let mut pending := [bridgeArgs[24]!]
      let mut visited : Std.HashSet ExprStructEq := {}
      let mut responseSeen := false
      let mut count : Nat := 0
      for _ in [:65536] do
        if responseSeen then break
        match pending with
        | [] => break
        | e :: rest =>
          pending := rest
          count := count+1
          let key : ExprStructEq := ⟨e⟩
          if visited.contains key then continue
          visited := visited.insert key
          if e.isConstOf response then responseSeen := true
          match e with
          | .app f a => pending := f :: a :: pending
          | .lam _ t b _ | .forallE _ t b _ => pending := b :: t :: pending
          | .letE _ t v b _ => pending := v :: b :: t :: pending
          | .mdata _ b | .proj _ _ b => pending := b :: pending
          | _ => pure ()
      unless responseSeen do
        throwError "Missing rational-response primitive in actual bridge slot24 within65536"
      let tensorArgs := tensorCall.getAppArgs
      unless tensorArgs.size ≥ 18 do throwError "Cached tensor arity too small"
      for i in [:18] do
        unless (← isDefEq tensorArgs[tensorArgs.size-18+i]! actualPayload[i]!) do
          throwError "Cached tensor changed SAME original payload {payload[i]!}"
      unless (← isDefEq bridgeArgs[13]! actualPayload[7]!) do
        throwError "Bridge changed SAME original parameter family"
      unless (← isDefEq bridgeArgs[16]! actualPayload[16]!) do
        throwError "Bridge changed SAME Psi"
      unless tensorCall.isAppOfArity tensor tensorArity do
        throwError "Bridge tensor argument is not the literal complete original tensor application"
      let directTensorArgs := tensorCall.getAppArgs
      for i in [:18] do
        unless (← isDefEq directTensorArgs[directTensorArgs.size-18+i]! actualPayload[i]!) do
          throwError "Bridge tensor input changed SAME original payload {payload[i]!}"
      withOptions (fun o => o.setBool `pp.proofs true) do
        logInfo m!"FEIT_ORIGINAL_TENSOR_APPLICATION {tensorCall}"
        logInfo m!"FEIT_ORIGINAL_BRIDGE_APPLICATION {bridgeCall}"
      logInfo m!"FEIT_PROVIDER_PASS rawPops={count} cap=65536 tensorArity={tensorArity} bridgeArity=27 samePayload=18 sameParamPsi=true responsePositiveInSlot24=true rootBridgeExact=true tensorInSlot26=true noImportedBodyExpansion=true"

-- Exhaustive target-module stored declarations, including generated helpers.
run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8OriginalSameReturnSquareR69
  let some idx := environment.getModuleIdx? moduleName | throwError "Missing target module"
  let some data := environment.header.moduleData[idx.toNat]? | throwError "Missing inventory"
  for target in data.constNames do
    let info ← getConstInfo target
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial inventory declaration"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing mandatory inventory VALUE {target}"
    for e in #[info.type,value] do
      if e.hasSorry || e.hasSyntheticSorry || e.hasMVar || e.hasFVar || e.hasLooseBVars then
        throwError "Unclean inventory TYPE/VALUE {target}"
    let kind := match info with
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {target} kind={kind} typeAndValueClean=true"
  logInfo m!"FEIT_UNFILTERED_INVENTORY count={data.constNames.size}"

end Feit.Resume69E8OriginalSameReturnSquareOwnR69
