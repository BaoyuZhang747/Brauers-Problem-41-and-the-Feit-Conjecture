import Feit.CarterExtremeOriginalQuadraticR17
import Feit.CarterOriginalPositiveConjugateR16

/-! The original corrected D transports a positive normalization for every
actual extreme Gamma witness. The source quadratic is constructed on the
original carrier, without restricting the witness to the ambient base. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalExtremePositiveConjugateR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterConstructedOriginalDataR16 CarterConstructedLongestFactsR15
open CarterRelativeActionR14 CarterOffGammaRawReverseR15
open CarterArbitraryMovingThetaR15 CarterOriginalCorrectedActionR16
open CarterCoefficientIntertwinerR15 CarterOriginalPositiveConjugateR16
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
  (base : P.Base) (alpha : I) (haJ : alpha ∉ J)
  (hbase : insert alpha J ⊆ base.support)
  (u v : D.W) (hu : C.imageSimple u J = J)
  (hv : v = wall C (allBaseChoices C) base J alpha) (hsquare : v ^ 2 = 1)
  {d : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
  (hpair : pairStabilizes C J rho v)
  (hunequal : unequalRankOneDegrees C (original_geometry C hstruct hroot hlevi)
    base J alpha hbase rho)
  (hray : PositiveExtremeRayR17.ExtremePositiveRay
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi)
      (allBaseChoices C) J rho) (relativeRoot C J alpha))
  (Xi : Representation ℂ
    (CyclicLiftQuotientR14.carrier F.phi (C.levi J) (C.representative u)) (Fin d → ℂ))
  (hext : ∀ l : C.levi J,
    Xi (lowerHom F.phi (C.levi J) (C.representative u) l) = rho l)
  (hpositive : Set.MapsTo (relativeEquiv C J u hu)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho)
    (positiveRelativeGamma C (original_geometry C hstruct hroot hlevi) (allBaseChoices C) J rho))
  (S0 : (Module.End ℂ (Fin d → ℂ))ˣ)
  (hS0 : ∀ (l : C.levi J) (x : Fin d → ℂ),
    S0.val (rho (inverseLeviAction (C.levi J) (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes
        C hstruct.2.2.2.2.1 (hroot hstruct) J v hpair.1) l) x) = rho l (S0.val x))

local notation "hg" => original_geometry C hstruct hroot hlevi
local notation "CP" => standardInducedSpace C (standardGeometry C (hg)) J hJ rho

include hproduct htwo hunramified hequal hG1 hG2 hirr hcusp hpositive
  haJ hbase hv hsquare hunequal hray in
theorem exists_extreme_positive_conjugate
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes
        C hstruct.2.2.2.2.1 (hroot hstruct) J v hpair.1) S0.val hS0
    let w := u * v * u⁻¹
    let hw := CarterSourceConjugatePairR16.pairStabilizes_conjugate
      C hstruct.2.2.2.2.1 (hroot hstruct) F J u hu rho Xi hext v hpair
    ∃ t : ℂ × ℚ, PositiveNormalization (E.toLinearMap : Module.End ℂ CP) t ∧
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
      E' ≠ 0 ∧ ∃ beta : ℂ,
        PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) (beta, t.2) ∧
        Q.val.comp ((t.1 • (E.toLinearMap : Module.End ℂ CP)).comp Q.inv) =
          beta • (E'.toLinearMap : Module.End ℂ CP) ∧
        ∀ t' : ℂ × ℚ, PositiveNormalization (E'.toLinearMap : Module.End ℂ CP) t' →
          t' = (beta, t.2) := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  dsimp only
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨t, ht⟩ := CarterExtremeOriginalQuadraticR17.exists_positive_normalization
    C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
    htwo' hunramified' hequal' pin (hproduct hstruct) hstruct.2.2.2.2.2.2
    (hG1 hstruct) (hG2 hstruct) J hJ base alpha haJ hbase v hv hsquare
    rho hirr hcusp hpair hunequal hray S0 hS0 z hz
  have hvne : v ≠ 1 := by
    rw [hv]
    exact CarterAdmissibleOutsideParabolicR16.wall_ne_one
      C (allBaseChoices C) base J alpha hbase haJ
  obtain ⟨Q, hQ, hQr, S, hS, hSp, hne, hnorm⟩ :=
    CarterOriginalPositiveConjugateR16.exists_positive_normalization
      C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
      F J hJ u v hu rho hirr hcusp hpair Xi hext hpositive S0.val hS0
      r horder hweyl z hz hvne
  obtain ⟨beta, hbeta, hconj, huniq⟩ := hnorm t.1 ht.1 t.2 ht.2.1 ht.2.2
  exact ⟨t, ht, Q, hQ, hQr, S, hS, hSp, hne, beta, hbeta, hconj, huniq⟩

end Feit.CarterOriginalExtremePositiveConjugateR17
