import Feit.CarterOriginalCoxeterFamilyR18
import Feit.CarterSourceMatrixInvarianceR18
import Feit.HeckeDiagramEquivarianceR18

/-! The original hypotheses give rational and complex diagram actions and
full evaluator equivariance on the SAME actual Coxeter family and corrected
unit. Evaluator injectivity and full-commutant recognition remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalHeckeActionR18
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


private theorem quadratic_relation {B : Type*} [Ring B] [_root_.Algebra ℂ B]
    (a : B) (q : ℂ) (h : a * a = (q - 1) • a + q • (1 : B)) :
    (a - algebraMap ℂ B q) * (a + 1) = 0 := by
  have hh : a * a = (algebraMap ℂ B q - 1) * a + algebraMap ℂ B q := by
    simpa only [_root_.Algebra.smul_def, map_sub, map_one, mul_one] using h
  calc
    _ = a * a - ((algebraMap ℂ B q - 1) * a + algebraMap ℂ B q) := by
      simp only [sub_mul, mul_add, mul_one, one_mul]
      abel
    _ = 0 := sub_eq_zero.mpr hh

private theorem rational_equivariance {ι V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℚ V] [IsScalarTower ℚ ℂ V]
    (M : CoxeterMatrix ι) (param : ι → ℚ) (tau : Equiv.Perm ι)
    (hM : ∀ i j, M (tau i) (tau j) = M i j)
    (hp : ∀ i, param (tau i) = param i)
    (E : CoxeterHeckePresentationR2.Algebra ℚ M param →ₐ[ℚ] Module.End ℂ V)
    (Q : (Module.End ℂ V)ˣ)
    (hQ : ∀ i,
      Q.val.comp ((E (CoxeterHeckePresentationR2.generator ℚ M param i)).comp Q.inv) =
        E (CoxeterHeckePresentationR2.generator ℚ M param (tau i)))
    (x : CoxeterHeckePresentationR2.Algebra ℚ M param) :
    Q.val.comp ((E x).comp Q.inv) =
      E (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp x) := by
  let Phi : Module.End ℂ V →ₐ[ℚ] Module.End ℂ V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Q).conjAlgEquiv ℚ).toAlgHom
  have heq : Phi.comp E = E.comp
      (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp).toAlgHom := by
    apply CoxeterHeckePresentationR2.hom_ext ℚ M param
    intro i
    change Phi (E (CoxeterHeckePresentationR2.generator ℚ M param i)) =
      E (HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp
        (CoxeterHeckePresentationR2.generator ℚ M param i))
    rw [HeckeDiagramAutomorphismR18.automorphism_generator]
    exact hQ i
  exact congrArg
    (fun f : CoxeterHeckePresentationR2.Algebra ℚ M param →ₐ[ℚ] Module.End ℂ V => f x) heq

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
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_equivariant_hecke_action
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let X₀ := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product rho
    let R := Representation.coind (C.parabolic b J).subtype X₀
    ∃ T : Finset (X ⧸ C.rootSpan J),
    ∃ hTall : ∀ q ∈ T, q ∈ relativeGamma C (hg) (allBaseChoices C) J rho,
    ∃ hlin : LinearIndependent ℚ (fun q : T => (q : X ⧸ C.rootSpan J)),
    let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
      (allBaseChoices C) J rho T hTall hlin
    ∃ cs : CoxeterSystem M (InvolutionWordLengthR17.generated
      (simple C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T hTall)),
      (∀ i : T, cs.simple i =
        generator C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
          (allBaseChoices C) J rho T hTall i) ∧
      (∀ q ∈ T, q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho) ∧
      Submodule.span ℚ (T : Set (X ⧸ C.rootSpan J)) =
        rootSpace C (hg) (allBaseChoices C) J rho ∧
      (∀ q ∈ positiveRelativeGamma C (hg) (allBaseChoices C) J rho,
        NonnegativeCombination T q) ∧
      (∀ q ∈ T, ExtremePositiveRay
        (positiveRelativeGamma C (hg) (allBaseChoices C) J rho) q) ∧
      generatorSubgroup C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho T =
        CarterGammaSimpleFamilyR17.reflectionSubgroup
          C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C) J rho ∧
      (∀ a ∈ Gamma C (hg) (allBaseChoices C) J rho, relativeRoot C J a ∈ T →
        ∃ beta : P.Base, insert a J ⊆ beta.support ∧
          ∀ c ∈ Gamma C (hg) (allBaseChoices C) J rho, beta.IsPos c ↔ b.IsPos c) ∧
      ∃ A : T → Representation.IntertwiningMap R R, ∃ param : T → ℚ,
        (∀ i : T,
          A i ∈ CarterCoefficientSupportSpaceR16.supportSpace (C.parabolic b J) X₀
            (C.representative (chosenWeyl C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
              (allBaseChoices C) J rho i (hTall i i.property))) ∧
          A i ≠ 0 ∧ 1 < param i ∧
          (A i).toLinearMap * (A i).toLinearMap =
            (((param i : ℚ) : ℂ) - 1) • (A i).toLinearMap +
              ((param i : ℚ) : ℂ) • (1 : Module.End ℂ
                (Representation.coindV (C.parabolic b J).subtype X₀)) ∧
          LinearIndependent ℂ ![(A i).toLinearMap, 1]) ∧
        (∀ i j : T,
          CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M i j) =
            CoxeterHeckePresentationR2.word (fun k => (A k).toLinearMap)
              (CoxeterSystem.braidWord M j i)) ∧
        (∀ i j : T, ¬Even (M i j) → param i = param j) ∧
        ∃ Q : (Module.End ℂ CP)ˣ, ∃ tau : Equiv.Perm ↥T,
          Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
            (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
          (∀ i : T,
            (∃ c : ℚ, 0 < c ∧ relativeEquiv C J u hu (i : X ⧸ C.rootSpan J) =
              c • (tau i : X ⧸ C.rootSpan J)) ∧
            Q.val.comp ((A i).toLinearMap.comp Q.inv) = (A (tau i)).toLinearMap ∧
            param i = param (tau i)) ∧
          ∃ hM : ∀ i j, M (tau i) (tau j) = M i j,
          ∃ hp : ∀ i, param (tau i) = param i,
          let q : T → ℂ := fun i => (param i : ℂ)
          let hpC : ∀ i, q (tau i) = q i := fun i => congrArg (fun a : ℚ => (a : ℂ)) (hp i)
          let deltaQ := HeckeDiagramAutomorphismR18.automorphism ℚ M param tau hM hp
          let deltaC := HeckeDiagramAutomorphismR18.automorphism ℂ M q tau hM hpC
          ∃ EQ : CoxeterHeckePresentationR2.Algebra ℚ M param →ₐ[ℚ] Module.End ℂ CP,
          ∃ EC : CoxeterHeckePresentationR2.Algebra ℂ M q →ₐ[ℂ] Module.End ℂ CP,
            (∀ i, EQ (CoxeterHeckePresentationR2.generator ℚ M param i) =
              (A i).toLinearMap) ∧
            (∀ i, EC (CoxeterHeckePresentationR2.generator ℂ M q i) =
              (A i).toLinearMap) ∧
            (∀ i, deltaQ (CoxeterHeckePresentationR2.generator ℚ M param i) =
              CoxeterHeckePresentationR2.generator ℚ M param (tau i)) ∧
            (∀ i, deltaC (CoxeterHeckePresentationR2.generator ℂ M q i) =
              CoxeterHeckePresentationR2.generator ℂ M q (tau i)) ∧
            (∀ x, Q.val.comp ((EQ x).comp Q.inv) = EQ (deltaQ x)) ∧
            (∀ x, Q.val.comp ((EC x).comp Q.inv) = EC (deltaC x)) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  obtain ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
      A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction⟩ :=
    CarterOriginalCoxeterFamilyR18.exists_equivariant_coxeter_family
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  let M := matrix C hstruct.2.2.2.2.1 (hroot hstruct) (hg)
    (allBaseChoices C) J rho T hTall hlin
  have hM : ∀ i j, M (tau i) (tau j) = M i j :=
    CarterSourceMatrixInvarianceR18.matrix_invariant
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      F J hJ u hu rho Xi hext T hTall tau (fun i => (haction i).1) hlin
  have hp : ∀ i, param (tau i) = param i := fun i => (haction i).2.2.symm
  let q : T → ℂ := fun i => (param i : ℂ)
  have hpC : ∀ i, q (tau i) = q i :=
    fun i => congrArg (fun a : ℚ => (a : ℂ)) (hp i)
  let t : T → Module.End ℂ CP := fun i => (A i).toLinearMap
  have hquadC (i : T) :
      (t i - algebraMap ℂ (Module.End ℂ CP) (q i)) * (t i + 1) = 0 :=
    quadratic_relation (t i) (q i) (hA i).2.2.2.1
  have hquadQ (i : T) :
      (t i - algebraMap ℚ (Module.End ℂ CP) (param i)) * (t i + 1) = 0 := by
    have hm : algebraMap ℚ (Module.End ℂ CP) (param i) =
        algebraMap ℂ (Module.End ℂ CP) (q i) := by
      change algebraMap ℚ (Module.End ℂ CP) (param i) =
        algebraMap ℂ (Module.End ℂ CP) (algebraMap ℚ ℂ (param i))
      exact IsScalarTower.algebraMap_apply ℚ ℂ (Module.End ℂ CP) (param i)
    rw [hm]
    exact hquadC i
  have hb (i j : T) :
      CoxeterHeckePresentationR2.word t (CoxeterSystem.braidWord M i j) =
        CoxeterHeckePresentationR2.word t (CoxeterSystem.braidWord M j i) := by
    have hv := hbraid i j
    dsimp only [t, M, standardInducedSpace, standardInflated, standardGeometry,
      LeviSplit.projection, inflate] at hv ⊢
    exact hv
  let EQ := CoxeterHeckePresentationR2.evaluate ℚ M param t hquadQ hb
  let EC := CoxeterHeckePresentationR2.evaluate ℂ M q t hquadC hb
  refine ⟨T, hTall, hlin, cs, hcs, hT, hspan, hgen, hrays, hgroup, hadapt,
    A, param, hA, hbraid, hodd, Q, tau, hQ, hQr, haction, hM, hp, EQ, EC,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CoxeterHeckePresentationR2.evaluate_generator ℚ M param t hquadQ hb
  · exact CoxeterHeckePresentationR2.evaluate_generator ℂ M q t hquadC hb
  · exact HeckeDiagramAutomorphismR18.automorphism_generator ℚ M param tau hM hp
  · exact HeckeDiagramAutomorphismR18.automorphism_generator ℂ M q tau hM hpC
  · intro x
    apply rational_equivariance M param tau hM hp EQ Q ?_ x
    intro i
    have hgi : EQ (CoxeterHeckePresentationR2.generator ℚ M param i) = t i :=
      CoxeterHeckePresentationR2.evaluate_generator ℚ M param t hquadQ hb i
    have hgt : EQ (CoxeterHeckePresentationR2.generator ℚ M param (tau i)) = t (tau i) :=
      CoxeterHeckePresentationR2.evaluate_generator ℚ M param t hquadQ hb (tau i)
    calc
      _ = Q.val.comp ((t i).comp Q.inv) :=
        congrArg (fun B : Module.End ℂ CP => Q.val.comp (B.comp Q.inv)) hgi
      _ = t (tau i) := (haction i).2.1
      _ = EQ (CoxeterHeckePresentationR2.generator ℚ M param (tau i)) := hgt.symm
  · intro x
    exact HeckeDiagramEquivarianceR18.evaluate_equivariant ℂ M q tau hM hpC
      t hquadC hb Q (fun i => (haction i).2.1) x

end Feit.CarterOriginalHeckeActionR18
