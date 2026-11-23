import Feit.CarterExtremeFamilyReturnR18
import Feit.CarterOriginalHeckeRealizationR18
import Feit.CarterFiniteModelHeckeRealizationR18

/-! The original hypotheses produce one whole-Xi coefficient model and one
simultaneous return record. Its already chosen normalization family is
restricted to the constructed simple rays; its positive square root also
defines the original complex corrected unit. The SAME generators and
parameters give a coefficient-field realization with the full tensor square.
No selected-component or coefficient-fixedness conclusion is added here. -/
noncomputable section
open scoped TensorProduct Classical
namespace Feit.CarterCoefficientRealizationOfReturnR19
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


private theorem transport_parameter_family
    (R : Type*) [CommRing R] {ι Z O : Type*} [Semiring Z] [Algebra R Z]
    (M : CoxeterMatrix ι) (q q' : ι → R) (hqq : q = q')
    (tau : Equiv.Perm ι) (hM : ∀ i j, M (tau i) (tau j) = M i j)
    (hp : ∀ i, q (tau i) = q i) (hp' : ∀ i, q' (tau i) = q' i)
    (A : ι → Z) (observe act : Z → O)
    (Phi : CoxeterHeckePresentationR2.Algebra R M q ≃ₐ[R] Z)
    (hgen : ∀ i, Phi (CoxeterHeckePresentationR2.generator R M q i) = A i)
    (haction : ∀ x, act (Phi x) =
      observe (Phi (HeckeDiagramAutomorphismR18.automorphism R M q tau hM hp x))) :
    ∃ Phi' : CoxeterHeckePresentationR2.Algebra R M q' ≃ₐ[R] Z,
      (∀ i, Phi' (CoxeterHeckePresentationR2.generator R M q' i) = A i) ∧
      (∀ x, act (Phi' x) =
        observe (Phi' (HeckeDiagramAutomorphismR18.automorphism R M q' tau hM hp' x))) := by
  cases hqq
  exact ⟨Phi, hgen, haction⟩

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
  (u : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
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

include hproduct htwo hunramified hequal hG1 hG2 hcusp hpositive hwhole in
theorem exists_for_return
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (W : letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u) (F.levi_map J) (hn);
      CarterExtremeFamilyReturnR18.FamilyReturn
        C hstruct hroot hlevi F J hJ u hu rho hirr Xi hext hB r horder hweyl) :
    letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
      (F.levi_map J) (hn)
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    ∃ hrays : ∀ q ∈ T, ExtremePositiveRay
      (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q,
    let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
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
        ∃ Q : (Module.End ℂ CP)ˣ, ∃ tau : Equiv.Perm ↥T,
          Q.val = CarterOriginalCorrectedPeriodR16.corrected C (hBN)
            (hroot hstruct) (hg) F J hJ u hu rho Xi hext W.extension.z ∧ Q ^ r = 1 ∧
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
  letI := CyclicLiftQuotientR14.lowerNormal F.phi (C.levi J) (C.representative u)
    (F.levi_map J) (hn)
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  have hcomplex := CarterOriginalHeckeRealizationR18.exists_equivariant_hecke_realization
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive hwhole
    r horder hweyl W.extension.z W.extension.z_square
  dsimp only at hcomplex
  obtain ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp,
    EQ, EC, hEQ, hEC, hdeltaQ, hdeltaC, heqQ, heqC, hECinj, Phi, hPhiEnd,
    hPhi, hPhiAction⟩ := hcomplex
  let rayIndex : T → Ray := fun i => ⟨i.val, hTall i i.property, hrays i i.property⟩
  let tuples := fun i : T => W.normalizations.data (rayIndex i)
  have ht (i : T) := W.normalizations.valid (rayIndex i)
  let M := matrix C (hBN) (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall hlin
  have hmodel := CarterFiniteModelHeckeRealizationR18.exists_model_realization
    C J F.phi (C.representative u) rho Xi hext hirr hB (hg) hJ
    (hBN) (hroot hstruct) (allBaseChoices C) (hproduct hstruct) pin
    (fun i : T => (i : X ⧸ C.rootSpan J)) (fun i => hTall i i.property)
    tuples ht A (fun i => (hA i).1) param (fun i => (hA i).2.2.1)
    (fun i => (hA i).2.2.2.1) M hbraid
  have hq : (fun i : T => algebraMap K ℂ (param i : K)) =
      (fun i : T => (param i : ℂ)) := by
    funext i
    exact map_ratCast (algebraMap K ℂ) (param i)
  have hPhiPackage := transport_parameter_family ℂ M
    (fun i : T => (param i : ℂ)) (fun i : T => algebraMap K ℂ (param i : K))
    hq.symm tau hM
    (fun i => congrArg (fun a : ℚ => (a : ℂ)) (hp i))
    (fun i => congrArg (fun a : ℚ => algebraMap K ℂ (a : K)) (hp i))
    A (fun S => S.toLinearMap) (fun S => Q.val.comp (S.toLinearMap.comp Q.inv))
    Phi hPhi hPhiAction
  obtain ⟨PhiC, hPhiC, hPhiCAction⟩ := hPhiPackage
  have hmodelResult := hmodel PhiC hPhiC
  obtain ⟨Psi, hparam, hPsi, hSquare⟩ := hmodelResult
  dsimp only
  refine ⟨T, hTall, hlin, hrays, cs, hcs, hT, hspan, hgen, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp, ?_⟩
  exact ⟨PhiC, hPhiC, hPhiCAction, Psi, hparam, hPsi, hSquare⟩

end Feit.CarterCoefficientRealizationOfReturnR19
