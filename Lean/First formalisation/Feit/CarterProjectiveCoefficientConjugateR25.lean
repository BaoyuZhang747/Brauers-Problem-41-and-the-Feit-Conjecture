import Feit.CarterProjectiveRepresentationEquivalenceR24
import Feit.CarterProjectiveThetaTransportR25
import Feit.CarterAssociatedCoefficientConjugateR17

/-! Transport the actual coefficient operator to the associated original
carrier. The derived representation equivalence gives a genuine conjugate
self-intertwiner with literal conjugate representative support. -/
noncomputable section
open scoped Classical
namespace Feit.CarterProjectiveCoefficientConjugateR25
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterThetaCoefficientReturnR14
open ParabolicLeviProjectionR13 RadicalAverageTranslationR14 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_supported_conjugate {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (w v : D.W) (hw : C.imageSimple w J = K) (a : D.N)
    (ha : QuotientGroup.mk' (D.B.subgroupOf D.N) a = w) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (hirr : Representation.IsIrreducible rho) (hcusp : Cuspidal C J rho)
    (hpair : pairStabilizes C J rho v)
    (hsign : ∀ i ∈ Gamma C hgeo longest J rho,
      b.IsPos (C.act w i) ↔ b.IsPos i)
    (T : Module.End ℂ (Fin d → ℂ))
    (hT : ∀ (l : C.levi J) (x : Fin d → ℂ),
      T (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
          l) x) = rho l (T x))
    :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) T hT
    let rho' := transportedRho C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) rho
    ∃ c0 : ℚ, c0 ≠ 0 ∧
    ∃ e : Representation.Equiv (Representation.coind (C.parabolic b J).subtype
        (standardInflated C (standardGeometry C hgeo) J hJ rho)) (Representation.coind (C.parabolic b K).subtype
        (standardInflated C (standardGeometry C hgeo) K hK rho')),
      (∀ f, (e f).val = theta (K := ℂ) (C.radical b K) (a : G) f.val) ∧
      (∀ g, (e.symm g).val = rationalTheta (K := ℂ) (C.radical b J) (a : G)⁻¹
        c0⁻¹ g.val) ∧
      ∃ c : ℚ, c ≠ 0 ∧
      ∃ B : Representation.IntertwiningMap (Representation.coind (C.parabolic b K).subtype
        (standardInflated C (standardGeometry C hgeo) K hK rho'))
          (Representation.coind (C.parabolic b K).subtype
        (standardInflated C (standardGeometry C hgeo) K hK rho')),
        B.toLinearMap = e.toLinearMap.comp
          (E.toLinearMap.comp e.symm.toLinearMap) ∧
        (∀ g, (B g).val = T.compLeft G
          (rationalTheta (K := ℂ) (C.radical b K)
            ((a : G) * C.representative v * (a : G)⁻¹)
            c g.val)) ∧
        ∀ y : Fin d → ℂ, ∀ x : G,
          (¬ ∃ p : C.parabolic b K, ∃ q : C.parabolic b K,
            x = (p : G) * ((a : G) * C.representative v * (a : G)⁻¹) * (q : G)) →
          (B (supportedUnit (C.parabolic b K)
            (standardInflated C (standardGeometry C hgeo) K hK rho') y)).val x = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
    rho (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) T hT
  let rho' := transportedRho C J K (a : G)
    (inverse_levi_mem C hBN hroot J K w hw a ha) rho
  obtain ⟨c0, hc0, e, he, hi⟩ := CarterProjectiveRepresentationEquivalenceR24.exists_equiv
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J K hJ hK w hw a ha rho hirr hcusp hsign
  obtain ⟨c, hc, ht⟩ := CarterProjectiveThetaTransportR25.theta_transport
    C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
    J K hJ hK w v hw rho hirr hcusp hpair hsign a (C.lift v) ha (C.lift_quotient v)
  let B : Representation.IntertwiningMap (Representation.coind (C.parabolic b K).subtype
        (standardInflated C (standardGeometry C hgeo) K hK rho'))
      (Representation.coind (C.parabolic b K).subtype
        (standardInflated C (standardGeometry C hgeo) K hK rho')) :=
    e.toIntertwiningMap.comp
      (E.comp e.symm.toIntertwiningMap)
  have hvalue (g : standardInducedSpace C (standardGeometry C hgeo) K hK rho') :
      (B g).val = T.compLeft G (rationalTheta (K := ℂ) (C.radical b K)
        ((a : G) * C.representative v * (a : G)⁻¹)
        c g.val) := by
    let f := e.symm g
    have hE : (E f).val = T.compLeft G
        (theta (K := ℂ) (C.radical b J) (C.representative v) f.val) := rfl
    have hcommute (q : G → Fin d → ℂ) :
        theta (K := ℂ) (C.radical b K) (a : G) (T.compLeft G q) =
          T.compLeft G (theta (K := ℂ) (C.radical b K) (a : G) q) := by
      have hU : (C.radical b K).map (1 : MulAut G).toMonoidHom = C.radical b K := by
        change (C.radical b K).map (MonoidHom.id G) = C.radical b K
        exact Subgroup.map_id _
      have h := RadicalAverageTransportR14.transport_theta (1 : MulAut G)
        T (C.radical b K) (a : G)
      rw [hU] at h
      exact (LinearMap.congr_fun h q).symm
    have hg : theta (K := ℂ) (C.radical b K) (a : G) f.val = g.val := by
      rw [← he]
      exact congrArg Subtype.val (e.apply_symm_apply g)
    have htransport : theta (K := ℂ) (C.radical b K) (a : G)
        (theta (K := ℂ) (C.radical b J) (C.representative v) f.val) =
        rationalTheta (K := ℂ) (C.radical b K)
          ((a : G) * C.representative v * (a : G)⁻¹) c g.val := by
      have h := ht f
      rw [hg] at h
      simpa only [RootCoordinates.representative, rationalTheta, LinearMap.smul_apply] using h
    change (e (E f)).val = _
    calc
      _ = theta (K := ℂ) (C.radical b K) (a : G) (E f).val := he (E f)
      _ = theta (K := ℂ) (C.radical b K) (a : G)
          (T.compLeft G (theta (K := ℂ) (C.radical b J)
            (C.representative v) f.val)) :=
        congrArg (theta (K := ℂ) (C.radical b K) (a : G)) hE
      _ = T.compLeft G (theta (K := ℂ) (C.radical b K) (a : G)
          (theta (K := ℂ) (C.radical b J) (C.representative v) f.val)) := hcommute _
      _ = _ := congrArg (T.compLeft G) htransport
  refine ⟨c0, hc0, e, he, hi, c, hc, B, rfl, hvalue, ?_⟩
  intro y x hx
  have hv := congrFun (hvalue (supportedUnit (C.parabolic b K)
    (standardInflated C (standardGeometry C hgeo) K hK rho') y)) x
  rw [hv]
  change T ((c : ℂ) •
    theta (K := ℂ) (C.radical b K) ((a : G) * C.representative v * (a : G)⁻¹)
      (supportedUnit (C.parabolic b K)
        (standardInflated C (standardGeometry C hgeo) K hK rho') y).val x) = 0
  rw [CarterCoefficientDoubleCosetSupportR15.theta_supportedUnit_eq_zero
    (C.parabolic b K) (C.radical b K) le_sup_right _ _ y x hx,
    smul_zero, map_zero]

end Feit.CarterProjectiveCoefficientConjugateR25
