import Feit.CarterOriginalConjugateScalarR16
import Feit.CarterOriginalOperatorIndependenceR16
import Feit.HeckePositiveParameterUniquenessR16

/-! The actual corrected D transports a source positive normalization to the
unique positive normalization on the conjugated original support line.
The target normalization is characterized intrinsically by its quadratic;
no standard-wall recognition or target quadratic is assumed. -/
noncomputable section
namespace Feit.CarterOriginalPositiveConjugateR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CarterCoefficientIntertwinerR15 CarterThetaCoefficientReturnR14
open ParabolicLeviProjectionR13 CoinductionSupport RadicalAverageTranslationR14
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

def PositiveNormalization {V : Type*} [AddCommGroup V] [Module ℂ V]
    (E : Module.End ℂ V) (t : ℂ × ℚ) : Prop :=
  t.1 ≠ 0 ∧ 1 < t.2 ∧
    (t.1 • E) * (t.1 • E) = ((t.2 : ℂ) - 1) • (t.1 • E) +
      (t.2 : ℂ) • (1 : Module.End ℂ V)

private theorem positive_normalization_of_line
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Q : (Module.End ℂ V)ˣ) (E E' : Module.End ℂ V)
    (a₀ c₀ : ℂ) (ha₀ : a₀ ≠ 0)
    (hline₀ : Q.val.comp ((a₀ • E).comp Q.inv) = c₀ • E')
    (hind : ∀ c : ℂ, c ≠ 0 → LinearIndependent ℂ ![c • E', (1 : Module.End ℂ V)])
    (a : ℂ) (q : ℚ) (hq : 1 < q)
    (hs : (a • E) * (a • E) = ((q : ℂ) - 1) • (a • E) +
      (q : ℂ) • (1 : Module.End ℂ V)) :
    ∃ beta : ℂ, PositiveNormalization E' (beta, q) ∧
      Q.val.comp ((a • E).comp Q.inv) = beta • E' ∧
      ∀ t : ℂ × ℚ, PositiveNormalization E' t → t = (beta, q) := by
  let Phi : Module.End ℂ V →ₐ[ℂ] Module.End ℂ V :=
    ((LinearMap.GeneralLinearGroup.toLinearEquiv Q).conjAlgEquiv ℂ).toAlgHom
  change Phi (a₀ • E) = c₀ • E' at hline₀
  let beta : ℂ := a / a₀ * c₀
  have hvalue : Phi (a • E) = beta • E' := by
    calc
      Phi (a • E) = Phi ((a / a₀) • (a₀ • E)) := by
        rw [smul_smul, div_mul_cancel₀ _ ha₀]
      _ = (a / a₀) • Phi (a₀ • E) := map_smul Phi _ _
      _ = beta • E' :=
        (congrArg (fun A : Module.End ℂ V => (a / a₀) • A) hline₀).trans
          (smul_smul (a / a₀) c₀ E')
  have hquad := congrArg Phi hs
  simp only [map_mul, map_add, map_smul, map_one, hvalue] at hquad
  have hbase : LinearIndependent ℂ ![E', (1 : Module.End ℂ V)] := by
    simpa only [one_smul] using hind 1 one_ne_zero
  have hone : (1 : Module.End ℂ V) ≠ 0 := by
    simpa using LinearIndependent.ne_zero (1 : Fin 2) hbase
  have hbeta : beta ≠ 0 := by
    intro hzero
    have hqK : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (lt_trans zero_lt_one hq).ne'
    apply smul_ne_zero hqK hone
    simpa only [hzero, zero_smul, zero_mul, smul_zero, zero_add] using hquad.symm
  refine ⟨beta, ⟨hbeta, hq, hquad⟩, hvalue, ?_⟩
  rintro ⟨beta', q'⟩ ⟨hbeta', hq', hquad'⟩
  have hscaled : ((beta' / beta) • (beta • E')) * ((beta' / beta) • (beta • E')) =
      ((q' : ℂ) - 1) • ((beta' / beta) • (beta • E')) +
        (q' : ℂ) • (1 : Module.End ℂ V) := by
    simpa only [smul_smul, div_mul_cancel₀ _ hbeta] using hquad'
  obtain ⟨hc, hqeq⟩ := HeckePositiveParameterUniquenessR16.scalar_and_parameter
    (beta • E') (hind beta hbeta) q' q hq' hq (beta' / beta) hquad hscaled
  apply Prod.ext _ hqeq
  calc
    beta' = (beta' / beta) * beta := (div_mul_cancel₀ _ hbeta).symm
    _ = beta := by rw [hc, one_mul]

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
theorem exists_positive_normalization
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
      E' ≠ 0 ∧ ∀ a : ℂ, a ≠ 0 → ∀ q : ℚ, 1 < q →
        let A : Module.End ℂ CP := a • E.toLinearMap
        A * A = ((q : ℂ) - 1) • A + (q : ℂ) • (1 : Module.End ℂ CP) →
        ∃ beta : ℂ, PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) (beta, q) ∧
          Q.val.comp (A.comp Q.inv) = beta • (E'.toLinearMap : Module.End ℂ CP) ∧
          ∀ t : ℂ × ℚ, PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) t →
            t = (beta, q) := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  have hresult := CarterOriginalConjugateScalarR16.exists_scalar_conjugate
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u v hu rho hirr hcusp hpair Xi hext hpositive T hT r horder hweyl z hz
  obtain ⟨Q, hQ, hp, S, hS, hSp, hne, c₀, hline₀⟩ := hresult
  refine ⟨Q, hQ, hp, S, hS, hSp, hne, ?_⟩
  intro a ha q hq hs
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
  have hind : ∀ c : ℂ, c ≠ 0 →
      LinearIndependent ℂ ![c • E', (1 : Module.End ℂ CP)] := by
    intro c hc
    exact CarterOriginalOperatorIndependenceR16.linearIndependent_one
      C hstruct.2.2.2.2.1 (hproduct hstruct) (hroot hstruct)
      (standardGeometry C (hg)) pin J hJ rho w hw S hS hwne c hc
  exact positive_normalization_of_line Q E E' a₀ c₀ ha₀ hline₀ hind a q hq hs

end Feit.CarterOriginalPositiveConjugateR16
