import Feit.CarterSimpleCoefficientValueR17
import Feit.CarterProductCoefficientUnitR17
import Feit.CarterCoefficientSchurR15

/-! Projective multiplication for an actual positive relative simple step.
The torus correction, lower coefficient scalar and original index quotient
remain explicit. No ambient length additivity or scalar-one claim is used. -/
noncomputable section
open scoped Classical
namespace Feit.CarterSimpleCoefficientProductR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterProductCoefficientUnitR17
open CarterRepresentativeDefectR15
open RadicalAverageTranslationR14 ParabolicLeviProjectionR13
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 CyclicIrreducibleExtension

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_scalar_product {p : ℕ} (hBN : SplitBNAxioms C p)
    (hroot : RootTransporterCorrespondence C) (hgeo : LeviGeometry C)
    (longest : SubsystemLongestChoices C)
    (htwo : FixedBaseTwoConstituents C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hunramified : FixedBaseUnramifiedRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    (hequal : FixedBaseEqualDegreeRawReverse C (standardGeometry C hgeo)
      (standardLongest C longest))
    {F : Type*} [Field F] [Fintype F] (pin : SplitFieldPinning C F)
    (hproduct : ReducedWordProduct C) (hcomm : OrderedCommutators C)
    (hstruct : StructuralDomain C p)
    (hG1Sig : ReducedGeometrySignature C p) (hG2Sig : AdditiveGeometrySignature C p)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [Representation.IsIrreducible rho]
    (hcusp : Cuspidal C J rho)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (v : D.W) (hv : pairStabilizes C J rho v)
    (hpos : (relativeEquiv C J v hv.1).symm q ∈
      positiveRelativeGamma C hgeo longest J rho)
    (n m : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n =
      chosenWeyl C hBN hroot hgeo longest J rho q hq)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    (T S Q : (Module.End ℂ (Fin d → ℂ))ˣ)
    (hT : ∀ l x, T.val (rho (inverseLeviAction (C.levi J) (n : G)
      (lift_mem_normalizer C hBN hroot J _
        (chosen_pair C hBN hroot hgeo longest J rho q hq).1 n hn) l) x) = rho l (T.val x))
    (hS : ∀ l x, S.val (rho (inverseLeviAction (C.levi J) (m : G)
      (lift_mem_normalizer C hBN hroot J v hv.1 m hm) l) x) = rho l (S.val x))
    (hQ : ∀ l x, Q.val (rho (inverseLeviAction (C.levi J)
      (C.representative (chosenWeyl C hBN hroot hgeo longest J rho q hq * v))
      (product_representative_mem_normalizer C hBN hroot J _ v
        (chosen_pair C hBN hroot hgeo longest J rho q hq).1 hv.1) l) x) = rho l (Q.val x))
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    let geo := standardGeometry C hgeo
    let s := chosenWeyl C hBN hroot hgeo longest J rho q hq
    let hs := (chosen_pair C hBN hroot hgeo longest J rho q hq).1
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    ∃ t : D.T, (n : G) * (m : G) = C.representative (s * v) * (t : G) ∧
      ∃ c r : ℂˣ,
        (T * S) * rho.asGroupHom (Subgroup.inclusion (torus_le_levi C J) t)⁻¹ =
          scalarUnit c * Q ∧
        (r : ℂ) = ((z ^ C.coxeter.length (s * v) : ℚ) : ℂ) /
          (((z ^ C.coxeter.length s : ℚ) : ℂ) * ((z ^ C.coxeter.length v : ℚ) : ℂ)) * c ∧
        (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
          rho (n : G) (lift_mem_normalizer C hBN hroot J s hs n hn) T.val hT).comp
          (coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
            le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
            rho (m : G) (lift_mem_normalizer C hBN hroot J v hv.1 m hm) S.val hS) =
          (r : ℂ) • coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
            le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
            rho (C.representative (s * v))
            (product_representative_mem_normalizer C hBN hroot J s v hs hv.1) Q.val hQ := by
  let geo := standardGeometry C hgeo
  let s := chosenWeyl C hBN hroot hgeo longest J rho q hq
  have hs := (chosen_pair C hBN hroot hgeo longest J rho q hq).1
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
  obtain ⟨t, ht, hU⟩ := exists_corrected_product_unit C hBN hroot J s v hs hv.1
    n m hn hm rho T S hT hS
  let tL : C.levi J := Subgroup.inclusion (torus_le_levi C J) t
  let U : (Module.End ℂ (Fin d → ℂ))ˣ := (T * S) * rho.asGroupHom tL⁻¹
  have hR := product_representative_mem_normalizer C hBN hroot J s v hs hv.1
  obtain ⟨c, hc⟩ := CarterCoefficientSchurR15.exists_scalar (C.levi J) rho
    (C.representative (s * v)) hR U hU Q hQ
  have hval : U.val = (c : ℂ) • Q.val := by
    have hh := congrArg Units.val hc
    change U.val = ((c : ℂ) • (1 : Module.End ℂ (Fin d → ℂ))) * Q.val at hh
    simpa only [smul_mul_assoc, one_mul] using hh
  let A := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
    rho (n : G) (lift_mem_normalizer C hBN hroot J s hs n hn) T.val hT
  let B := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
    rho (m : G) (lift_mem_normalizer C hBN hroot J v hv.1 m hm) S.val hS
  let H := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product
    rho (C.representative (s * v)) hR Q.val hQ
  let a : ℂ := (z ^ C.coxeter.length s : ℚ)
  let bcoef : ℂ := (z ^ C.coxeter.length v : ℚ)
  let k : ℂ := (z ^ C.coxeter.length (s * v) : ℚ)
  have hscaled : a • (bcoef • A.comp B) = k • ((c : ℂ) • H) := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hr := CarterSimpleCoefficientValueR17.coefficientTheta_comp_simple C hBN hroot
      hgeo longest htwo hunramified hequal pin hproduct hcomm (hG1Sig hstruct)
      (hG2Sig hstruct) J hJ rho inferInstance hcusp q hq hext v hv hpos n m hn hm
      T.val S.val f z hz
    have hrx := congrFun hr x
    rw [map_smul] at hrx
    change a • (bcoef • T.val (theta (C.radical b J) (n : G)
      (coefficientTheta (C.radical b J) (m : G) S.val f.val) x)) =
      k • ((c : ℂ) • Q.val (theta (C.radical b J) (C.representative (s * v)) f.val x))
    change a • (bcoef • T.val (theta (C.radical b J) (n : G)
      (coefficientTheta (C.radical b J) (m : G) S.val f.val) x)) =
      k • (T.val * S.val) (theta (C.radical b J) ((n : G) * (m : G)) f.val x) at hrx
    apply hrx.trans
    apply congrArg (fun y : Fin d → ℂ => k • y)
    have hf := CarterRepresentativeChangeR14.theta_right_source (C.parabolic b J)
      (inflate (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (geo.full J hJ).disjoint (geo.full J hJ).product rho)
      (C.radical b J) (C.representative (s * v)) (Subgroup.inclusion le_sup_left tL) f x
    change theta (C.radical b J) (C.representative (s * v) * (tL : G)) f.val x =
      inflate (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
        (geo.full J hJ).disjoint (geo.full J hJ).product rho
        (Subgroup.inclusion le_sup_left tL⁻¹)
        (theta (C.radical b J) (C.representative (s * v)) f.val x) at hf
    have hl := inflate_levi (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (geo.full J hJ).disjoint (geo.full J hJ).product rho tL⁻¹
    have he := hf.trans (congrArg (fun E : Module.End ℂ (Fin d → ℂ) =>
      E (theta (C.radical b J) (C.representative (s * v)) f.val x)) hl)
    rw [ht]
    have hu := congrArg (T.val * S.val) he
    change (T.val * S.val) (theta (C.radical b J)
      (C.representative (s * v) * (t : G)) f.val x) =
      U.val (theta (C.radical b J) (C.representative (s * v)) f.val x) at hu
    exact hu.trans (congrArg (fun E : Module.End ℂ (Fin d → ℂ) =>
      E (theta (C.radical b J) (C.representative (s * v)) f.val x)) hval)
  have hzQ : z ≠ 0 := by
    intro hz0
    have hcard : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := F)).ne'
    exact hcard (by simpa only [hz0, zero_pow (by decide : 2 ≠ 0)] using hz.symm)
  have ha : a ≠ 0 := Rat.cast_ne_zero.mpr (pow_ne_zero _ hzQ)
  have hb : bcoef ≠ 0 := Rat.cast_ne_zero.mpr (pow_ne_zero _ hzQ)
  have hk : k ≠ 0 := Rat.cast_ne_zero.mpr (pow_ne_zero _ hzQ)
  have hcombined : (a * bcoef) • A.comp B = (k * (c : ℂ)) • H := by
    simpa only [smul_smul] using hscaled
  have hop : A.comp B = (k / (a * bcoef) * (c : ℂ)) • H := by
    have hh := congrArg (fun E => (a * bcoef)⁻¹ • E) hcombined
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero ha hb), one_smul, smul_smul] at hh
    convert hh using 1 <;> congr 1 <;> ring
  let r : ℂˣ := Units.mk0 (k / (a * bcoef) * (c : ℂ))
    (mul_ne_zero (div_ne_zero hk (mul_ne_zero ha hb)) c.ne_zero)
  exact ⟨t, ht, c, r, hc, rfl, hop⟩

end Feit.CarterSimpleCoefficientProductR17
