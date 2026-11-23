import Feit.CarterOriginalConjugateSupportR16
import Feit.CarterConjugateSupportCellR16
import Feit.CarterSourceConjugatePairR16
import Feit.CarterOriginalSupportLineR16

/-! Actual corrected-D conjugation lies on the derived target support line.
The target pair is proved from the SAME Xi, and the literal conjugate cell is
identified by its torus defect. No target pair or scalar relation is assumed. -/
noncomputable section
namespace Feit.CarterOriginalConjugateScalarR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CarterCoefficientIntertwinerR15 CarterThetaCoefficientReturnR14
open ParabolicLeviProjectionR13 CoinductionSupport RadicalAverageTranslationR14
open CyclicLiftSourceTransportR14 (sourceUnit lowerHom)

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
theorem exists_scalar_conjugate
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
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
      E' ≠ 0 ∧ ∃ c : ℂ,
        Q.val.comp ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E.toLinearMap).comp Q.inv) =
            c • (E'.toLinearMap : Module.End ℂ CP) := by
  letI : Representation.IsIrreducible rho := hirr
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  obtain ⟨Q, hQ, hp, B, hB, hvalue, hsupp⟩ :=
    CarterOriginalConjugateSupportR16.exists_supported_conjugate
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u v hu rho hirr hcusp hpair Xi hext hpositive T hT r horder hweyl z hz
  let w := u * v * u⁻¹
  have hw := CarterSourceConjugatePairR16.pairStabilizes_conjugate
    C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v hpair
  obtain ⟨S, hS, hSp, hne, hval, hline⟩ :=
    CarterOriginalSupportLineR16.exists_normalized_support_line C hstruct.2.2.2.2.1
      (hproduct hstruct) (hroot hstruct) (standardGeometry C (hg)) pin
      J hJ rho w hw (orderOf w) (pow_orderOf_eq_one w)
  have hsupp' : ∀ y x,
      (¬ ∃ p : C.parabolic b J, ∃ q : C.parabolic b J,
        x = (p : G) * C.representative w * (q : G)) →
      (B (supportedUnit (C.parabolic b J)
        (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right ((hg).full b J hJ).disjoint
          ((hg).full b J hJ).product rho) y)).val x = 0 := by
    intro y x hx
    apply hsupp y x
    intro hx'
    exact hx ((CarterConjugateSupportCellR16.double_coset_conjugate_iff C J u v x).mp hx')
  obtain ⟨c, hc⟩ := hline B hsupp'
  refine ⟨Q, hQ, hp, S, hS, hSp, hne, c, ?_⟩
  exact hB.symm.trans (congrArg Representation.IntertwiningMap.toLinearMap hc)

end Feit.CarterOriginalConjugateScalarR16
