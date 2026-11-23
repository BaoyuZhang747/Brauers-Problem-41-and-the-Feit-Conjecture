import Feit.CarterProjectiveCompositionR24
import Feit.CarterSimpleCoefficientProductR17

/-! The actual original simple support product has a derived nonzero scalar
without a rational square-root normalization. Original coefficient units,
the literal torus defect and Schur scalar remain on the same source. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveSimpleProductR24
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterRelativeActionR14 CarterGammaCanonicalReflectionR17
open CarterCoefficientIntertwinerR15 CarterCoefficientCompositionR17
open CarterCoefficientProductDefectR17 CarterProductCoefficientUnitR17
open CarterRepresentativeDefectR15 CoefficientThetaCompositionR17
open RadicalAverageTranslationR14 ParabolicLeviProjectionR13
open CarterOffGammaRawReverseR15 PositiveExtremeRayR17 CyclicIrreducibleExtension

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_coefficientTheta_comp_simple {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (hG1 : FullToReducedGeometry C) (hG2 : AdditiveRootProduct C)
    (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (q : X ⧸ C.rootSpan J) (hq : q ∈ relativeGamma C hgeo longest J rho)
    (hext : ExtremePositiveRay (positiveRelativeGamma C hgeo longest J rho) q)
    (v : D.W) (hv : pairStabilizes C J rho v)
    (hpos : (relativeEquiv C J v hv.1).symm q ∈
      positiveRelativeGamma C hgeo longest J rho)
    (n m : D.N)
    (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n =
      chosenWeyl C hBN hroot hgeo longest J rho q hq)
    (hm : QuotientGroup.mk' (D.B.subgroupOf D.N) m = v)
    (T S : Module.End ℂ (Fin d → ℂ))
    :
    ∃ c : ℚ, c ≠ 0 ∧
      ∀ f : standardInducedSpace C (standardGeometry C hgeo) J hJ rho,
        coefficientTheta (C.radical b J) (n : G) T
            (coefficientTheta (C.radical b J) (m : G) S f.val) =
          (c : ℂ) • coefficientTheta (C.radical b J) ((n : G) * (m : G)) (T * S) f.val := by
  obtain ⟨c, hc, hraw⟩ := CarterProjectiveCompositionR24.exists_theta_comp C hBN hroot hgeo
    longest htwo hunramified hequal pin hproduct hcomm hG1 hG2 J J J hJ hJ hJ
    (chosenWeyl C hBN hroot hgeo longest J rho q hq) v
    (chosen_pair C hBN hroot hgeo longest J rho q hq).1 hv.1
    n m hn hm rho hirr hcusp
    (CarterExtremeSimpleStepR17.lifted_simple_step_admissible C hBN hroot hgeo
      longest J hJ rho q hq hext v hv hpos m hm)
  refine ⟨c, hc, ?_⟩
  intro f
  rw [coefficientTheta_comp_apply]
  simpa only [coefficientTheta, LinearMap.comp_apply, map_smul]
    using congrArg ((T * S).compLeft G) (hraw f)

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
    :
    let geo := standardGeometry C hgeo
    let s := chosenWeyl C hBN hroot hgeo longest J rho q hq
    let hs := (chosen_pair C hBN hroot hgeo longest J rho q hq).1
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal := (geo.full J hJ).normal
    ∃ r : ℂˣ,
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
  obtain ⟨k0, hk0, hvalue⟩ := exists_coefficientTheta_comp_simple C hBN hroot
    hgeo longest htwo hunramified hequal pin hproduct hcomm (hG1Sig hstruct)
    (hG2Sig hstruct) J hJ rho inferInstance hcusp q hq hext v hv hpos n m hn hm
    T.val S.val
  let k : ℂ := k0
  have hop : A.comp B = (k * (c : ℂ)) • H := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hrx := congrFun (hvalue f) x
    change T.val (theta (C.radical b J) (n : G)
      (coefficientTheta (C.radical b J) (m : G) S.val f.val) x) =
      (k * (c : ℂ)) • Q.val (theta (C.radical b J) (C.representative (s * v)) f.val x)
    change T.val (theta (C.radical b J) (n : G)
      (coefficientTheta (C.radical b J) (m : G) S.val f.val) x) =
      k • (T.val * S.val) (theta (C.radical b J) ((n : G) * (m : G)) f.val x) at hrx
    rw [mul_smul]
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
  let r : ℂˣ := Units.mk0 (k * (c : ℂ))
    (mul_ne_zero (Rat.cast_ne_zero.mpr hk0) c.ne_zero)
  exact ⟨r, hop⟩

end Feit.CarterProjectiveSimpleProductR24
