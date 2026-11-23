import Feit.CarterCorrectedCoefficientValueR16
import Feit.CarterUnitConjugateIntertwinerR16
import Feit.CarterOriginalCyclicExtensionR16
import Feit.CarterCoefficientDoubleCosetSupportR15

/-! Conjugation by the SAME actual corrected unit sends the original
coefficient endomorphism to a self-intertwiner supported on the literal
conjugate double coset. The unit is obtained from its proved original period;
neither a unit, support equation nor generator permutation is an input. -/
noncomputable section
namespace Feit.CarterOriginalConjugateSupportR16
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
theorem exists_supported_conjugate
    (r : ℕ) (horder : orderOf F.phi = r) (hweyl : u ^ r = 1)
    (z : ℚ) (hz : z ^ 2 = (Fintype.card k : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      ((hg).full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hstruct.2.2.2.2.1
        (hroot hstruct) J v hpair.1) T hT
    let A := sourceUnit F.phi (C.levi J) (C.representative u) Xi
    ∃ Q : (Module.End ℂ CP)ˣ,
      Q.val = CarterOriginalCorrectedPeriodR16.corrected C hstruct.2.2.2.2.1
        (hroot hstruct) (hg) F J hJ u hu rho Xi hext z ∧ Q ^ r = 1 ∧
      ∃ B : Representation.IntertwiningMap R R,
        B.toLinearMap = Q.val.comp ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E.toLinearMap).comp Q.inv) ∧
        (∀ f : CP, (B f).val = (A.val * T * A.inv).compLeft G
          (rationalTheta (K := ℂ) (C.radical b J)
            (C.representative u * C.representative v * (C.representative u)⁻¹)
            (z ^ C.coxeter.length (u * v * u⁻¹)) f.val)) ∧
        ∀ y : Fin d → ℂ, ∀ x : G,
          (¬ ∃ p : C.parabolic b J, ∃ q : C.parabolic b J,
            x = (p : G) *
              (C.representative u * C.representative v * (C.representative u)⁻¹) * (q : G)) →
          (B (supportedUnit (C.parabolic b J)
            (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
              le_sup_left le_sup_right ((hg).full b J hJ).disjoint
              ((hg).full b J hJ).product rho) y)).val x = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    ((hg).full b J hJ).normal
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right ((hg).full b J hJ).disjoint ((hg).full b J hJ).product
    rho (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hstruct.2.2.2.2.1
      (hroot hstruct) J v hpair.1) T hT
  let A := sourceUnit F.phi (C.levi J) (C.representative u) Xi
  obtain ⟨htwo', hunramified', hequal'⟩ :=
    original_fixed_facts C hstruct htwo hunramified hequal (hg)
  obtain ⟨Q, hQ, hp, hcov⟩ := CarterOriginalCyclicExtensionR16.exists_corrected_unit
    C hstruct hroot hlevi hproduct htwo hunramified hequal hG1 hG2
    F J hJ u hu rho hirr hcusp Xi hext hpositive r horder hweyl z hz
  have hc (g : G) : Q.val * R g = R (F.phi g) * Q.val := by
    rw [hQ]
    exact corrected_mul C (hg) J hJ rho hstruct.2.2.2.2.1 (hroot hstruct)
      F u hu Xi hext z g
  let B := CarterUnitConjugateIntertwinerR16.conjugate R F.phi Q hc
    (((z ^ C.coxeter.length v : ℚ) : ℂ) • E)
  have hB (f : CP) : (B f).val = (A.val * T * A.inv).compLeft G
      (rationalTheta (K := ℂ) (C.radical b J)
        (C.representative u * C.representative v * (C.representative u)⁻¹)
        (z ^ C.coxeter.length (u * v * u⁻¹)) f.val) := by
    have h := CarterCorrectedCoefficientValueR16.corrected_coefficient_value
      C hstruct.2.2.2.2.1 (hroot hstruct) (hg) (allBaseChoices C)
      htwo' hunramified' hequal' pin F (hproduct hstruct) hstruct.2.2.2.2.2.2
      (hG1 hstruct) (hG2 hstruct) J hJ u v hu rho hirr hcusp hpair Xi hext hpositive
      T hT (Q.inv f) z hz
    dsimp only at h
    rw [← hQ] at h
    have hi : Q.val (Q.inv f) = f :=
      congrArg (fun M : Module.End ℂ CP => M f) Q.val_inv
    rw [hi] at h
    exact h
  refine ⟨Q, hQ, hp, B, rfl, hB, ?_⟩
  intro y x hx
  have hb := congrFun (hB (supportedUnit (C.parabolic b J)
    (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right ((hg).full b J hJ).disjoint
      ((hg).full b J hJ).product rho) y)) x
  exact hb.trans (by
    change (A.val * T * A.inv)
      (((z ^ C.coxeter.length (u * v * u⁻¹) : ℚ) : ℂ) •
        theta (K := ℂ) (C.radical b J)
          (C.representative u * C.representative v * (C.representative u)⁻¹)
          (supportedUnit (C.parabolic b J)
            (inflate (C.parabolic b J) (C.levi J) (C.radical b J)
              le_sup_left le_sup_right ((hg).full b J hJ).disjoint
              ((hg).full b J hJ).product rho) y).val x) = 0
    rw [CarterCoefficientDoubleCosetSupportR15.theta_supportedUnit_eq_zero
      (C.parabolic b J) (C.radical b J) le_sup_right _ _ y x hx, smul_zero, map_zero])

end Feit.CarterOriginalConjugateSupportR16
