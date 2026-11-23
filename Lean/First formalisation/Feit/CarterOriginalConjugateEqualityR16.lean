import Feit.CarterOriginalConjugateScalarR16
import Feit.CarterOriginalOperatorIndependenceR16
import Feit.HeckePositiveParameterUniquenessR16

/-! Actual corrected-D conjugation of normalized original support operators.
The SAME derived target unit works for any nonzero source/target rescaling.
The two genuine positive quadratic relations remain explicit prerequisites;
the scalar ambiguity and equality of their parameters are then derived. -/
noncomputable section
namespace Feit.CarterOriginalConjugateEqualityR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CarterCoefficientIntertwinerR15 CarterThetaCoefficientReturnR14
open ParabolicLeviProjectionR13 CoinductionSupport RadicalAverageTranslationR14
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

private theorem normalized_conjugate_of_line
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : (Module.End ℂ V)ˣ) (E E' : Module.End ℂ V)
    (a₀ c₀ : ℂ) (ha₀ : a₀ ≠ 0)
    (hline₀ : Q.val.comp ((a₀ • E).comp Q.inv) = c₀ • E')
    (a beta : ℂ) (hbeta : beta ≠ 0)
    (hind : LinearIndependent ℂ ![beta • E', (1 : Module.End ℂ V)])
    (q₁ q₂ : ℚ) (hq₁ : 1 < q₁) (hq₂ : 1 < q₂)
    (hs : (a • E) * (a • E) = ((q₁ : ℂ) - 1) • (a • E) +
      (q₁ : ℂ) • (1 : Module.End ℂ V))
    (ht : (beta • E') * (beta • E') = ((q₂ : ℂ) - 1) • (beta • E') +
      (q₂ : ℂ) • (1 : Module.End ℂ V)) :
    Q.val.comp ((a • E).comp Q.inv) = beta • E' ∧ q₁ = q₂ := by
  let Phi : Module.End ℂ V →ₐ[ℂ] Module.End ℂ V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Q).conjAlgEquiv ℂ).toAlgHom
  change Phi (a₀ • E) = c₀ • E' at hline₀
  have hline : ∃ c : ℂ, Phi (a • E) = c • (beta • E') := by
    refine ⟨(a / a₀ * c₀) / beta, ?_⟩
    calc
      Phi (a • E) = Phi ((a / a₀) • (a₀ • E)) := by
        rw [smul_smul, div_mul_cancel₀ _ ha₀]
      _ = (a / a₀) • Phi (a₀ • E) := map_smul Phi _ _
      _ = (a / a₀ * c₀) • E' :=
        (congrArg (fun A : Module.End ℂ V => (a / a₀) • A) hline₀).trans
          (smul_smul (a / a₀) c₀ E')
      _ = ((a / a₀ * c₀) / beta) • (beta • E') := by
        rw [smul_smul, div_mul_cancel₀ _ hbeta]
  exact HeckePositiveParameterUniquenessR16.transported_eq Phi
    (a • E) (beta • E') hind q₁ q₂ hq₁ hq₂ hs ht hline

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
  (u v : D.W) (hu : C.imageSimple u J = J) {d : ℕ}
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hpair : pairStabilizes C J rho v)
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho
local notation "R" => induced C (hg) J hJ rho

variable (hpositive : Set.MapsTo (relativeEquiv C J u hu)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
  (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))
  (T : Module.End ℂ (Fin d → ℂ))
  (hT : ∀ (l : C.levi J) (x : Fin d → ℂ),
    T (rho (inverseLeviAction (C.levi J) (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hstruct.2.2.2.2.1
        (hroot hstruct) J v hpair.1) l) x) = rho l (T x))

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive in
theorem exists_normalized_conjugate
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) (hv : v ≠ 1) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hstruct.2.2.2.2.1
        (hroot hstruct) J v hpair.1) T hT
    let w := u * v * u⁻¹
    let hw := CarterSourceConjugatePairR16.pairStabilizes_conjugate
      C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v hpair
    ∃ Q : (Module.End ℂ CP)ˣ,
      Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
        (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
      ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      ∃ hS : ∀ (l : C.levi J) (x : Fin d → ℂ),
        S.val (rho (inverseLeviAction (C.levi J) (C.representative w)
          (CarterPairCoefficientR15.representative_mem_normalizer
            C hstruct.2.2.2.2.1 (hroot hstruct) J rho w hw) l) x) = rho l (S.val x),
      S ^ orderOf w = rho.asGroupHom
        ⟨C.representative w ^ orderOf w,
          CarterRepresentativeDefectR15.power_mem_levi C J w (orderOf w)
            (pow_orderOf_eq_one w)⟩ ∧
      let E' := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
        le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
        rho (C.representative w)
        (CarterPairCoefficientR15.representative_mem_normalizer
          C hstruct.2.2.2.2.1 (hroot hstruct) J rho w hw) S.val hS
      E' ≠ 0 ∧ ∀ (a b : ℂ), a ≠ 0 → b ≠ 0 →
        ∀ (q₁ q₂ : ℚ), 1 < q₁ → 1 < q₂ →
        let A : Module.End ℂ CP := a • E.toLinearMap
        let B : Module.End ℂ CP := b • E'.toLinearMap
        A * A = ((q₁ : ℂ) - 1) • A + (q₁ : ℂ) • (1 : Module.End ℂ CP) →
        B * B = ((q₂ : ℂ) - 1) • B + (q₂ : ℂ) • (1 : Module.End ℂ CP) →
        Q.val.comp (A.comp Q.inv) = B ∧ q₁ = q₂ := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  have hresult := CarterOriginalConjugateScalarR16.exists_scalar_conjugate
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u v hu rho hirr hcusp hpair Xi hext hpositive T hT r horder hweyl z hz
  obtain ⟨Q, hQ, hp, S, hS, hSp, hne, c₀, hline₀⟩ := hresult
  refine ⟨Q, hQ, hp, S, hS, hSp, hne, ?_⟩
  intro a beta ha hbeta q₁ q₂ hq₁ hq₂ hs ht
  let w := u * v * u⁻¹
  have hw := CarterSourceConjugatePairR16.pairStabilizes_conjugate
    C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v hpair
  let E : Module.End ℂ CP :=
    (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
    rho (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hstruct.2.2.2.2.1
      (hroot hstruct) J v hpair.1) T hT).toLinearMap
  let E' : Module.End ℂ CP :=
    (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
    rho (C.representative w)
    (CarterPairCoefficientR15.representative_mem_normalizer
      C hstruct.2.2.2.2.1 (hroot hstruct) J rho w hw) S.val hS).toLinearMap
  let a₀ : ℂ := ((z ^ C.coxeter.length v : ℚ) : ℂ)
  have ha₀ : a₀ ≠ 0 := Rat.cast_ne_zero.mpr
    (pow_ne_zero _ (CarterOriginalIndexR15.square_root_ne_zero z hz))
  have hwne : w ≠ 1 := by
    intro he
    have huv : u * v = u := mul_inv_eq_one.mp he
    exact hv (mul_left_cancel (huv.trans (mul_one u).symm))
  have hind := CarterOriginalOperatorIndependenceR16.linearIndependent_one
    C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct)
    (standardGeometry C (hg)) pin J hJ rho w hw S hS hwne beta hbeta
  exact normalized_conjugate_of_line Q E E' a₀ c₀ ha₀ hline₀
    a beta hbeta hind q₁ q₂ hq₁ hq₂ hs ht

end Feit.CarterOriginalConjugateEqualityR16
