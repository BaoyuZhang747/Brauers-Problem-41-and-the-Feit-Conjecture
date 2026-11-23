import Feit.CarterAssociatedCoefficientConjugateR17
import Feit.CarterLiftGammaComparisonR15
import Feit.CarterConjugateSupportCellR16
import Feit.CarterOriginalSupportLineR16

/-! The actual associated-carrier conjugate of the SAME coefficient unit
lies on a derived target support line with a nonzero scalar. Pair stability,
the torus defect, original nonvanishing and target irreducibility are proved. -/
noncomputable section
open scoped Classical
namespace Feit.CarterAssociatedCoefficientScalarR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15 CarterOffGammaRawReverseR15
open CarterCoefficientIntertwinerR15 CarterCoefficientSupportR15
open CarterThetaCoefficientReturnR14 CarterMovingRankOneR15
open ParabolicLeviProjectionR13 RadicalAverageTranslationR14 CoinductionSupport

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem exists_nonzero_scalar_conjugate {p : ℕ} (hBN : SplitBNAxioms C p)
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
    (S0 : (Module.End ℂ (Fin d → ℂ))ˣ)
    (hS0 : ∀ (l : C.levi J) (x : Fin d → ℂ),
      S0.val (rho (inverseLeviAction (C.levi J) (C.representative v)
        (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
          l) x) = rho l (S0.val x))
    (z : ℚ) (hz : z ^ 2 = (Fintype.card F : ℚ)) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full b J hJ).normal
    let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
      rho (C.representative v)
      (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1) S0.val hS0
    let rho' := transportedRho C J K (a : G)
      (inverse_levi_mem C hBN hroot J K w hw a ha) rho
    let v' := w * v * w⁻¹
    ∃ hp : pairStabilizes C K rho' v',
      ∃ e : Representation.Equiv (Representation.coind (C.parabolic b J).subtype
        (standardInflated C (standardGeometry C hgeo) J hJ rho))
        (Representation.coind (C.parabolic b K).subtype
          (standardInflated C (standardGeometry C hgeo) K hK rho')),
      (∀ f, (e f).val = rationalTheta (K := ℂ) (C.radical b K) (a : G)
        (z ^ C.coxeter.length w) f.val) ∧
      (∀ g, (e.symm g).val = rationalTheta (K := ℂ) (C.radical b J) (a : G)⁻¹
        (z ^ C.coxeter.length w⁻¹) g.val) ∧
      ∃ S : (Module.End ℂ (Fin d → ℂ))ˣ,
      ∃ hS : ∀ (l : C.levi K) (x : Fin d → ℂ),
        S.val (rho' (inverseLeviAction (C.levi K) (C.representative v')
          (CarterPairCoefficientR15.representative_mem_normalizer
            C hBN hroot K rho' v' hp) l) x) = rho' l (S.val x),
      S ^ orderOf v' = rho'.asGroupHom
        ⟨C.representative v' ^ orderOf v',
          CarterRepresentativeDefectR15.power_mem_levi C K v' (orderOf v')
            (pow_orderOf_eq_one v')⟩ ∧
      letI : ((C.radical b K).subgroupOf (C.parabolic b K)).Normal :=
        (hgeo.full b K hK).normal
      let E' := coefficientThetaMap (C.parabolic b K) (C.levi K) (C.radical b K)
        le_sup_left le_sup_right (hgeo.full b K hK).disjoint (hgeo.full b K hK).product
        rho' (C.representative v')
        (CarterPairCoefficientR15.representative_mem_normalizer C hBN hroot K rho' v' hp)
        S.val hS
      E' ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧
        e.toLinearMap.comp
          ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E.toLinearMap).comp e.symm.toLinearMap) =
            c • E'.toLinearMap := by
  letI : Representation.IsIrreducible rho := hirr
  letI : Nontrivial rho.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.levi J)) rho.asModule
  letI : Nontrivial (Fin d → ℂ) := rho.asModuleEquiv.symm.toEquiv.nontrivial
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full b J hJ).normal
  letI : ((C.radical b K).subgroupOf (C.parabolic b K)).Normal :=
    (hgeo.full b K hK).normal
  let E := coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product
    rho (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
    S0.val hS0
  let rho' := transportedRho C J K (a : G)
    (inverse_levi_mem C hBN hroot J K w hw a ha) rho
  let v' := w * v * w⁻¹
  have hp : pairStabilizes C K rho' v' :=
    (CarterGammaCharacterR15.pairStabilizes_iff C K rho'
      (movedRho C hBN hroot w J K hw rho)
      (CarterLiftGammaComparisonR15.transported_character_eq_moved
        C hBN hroot J K w hw a ha rho) v').mpr
      ((CarterMovingPairStabilizerR15.pairStabilizes_moving_iff
        C hBN hroot w v J K hw rho).mpr hpair)
  letI : Representation.IsIrreducible rho' :=
    (CarterTransportedIrreducibleR15.transportedRho_isIrreducible_iff
      C hBN hroot J K w hw a ha rho).mpr hirr
  obtain ⟨e, he, hi, B, hB, hvalue, hsupp⟩ :=
    CarterAssociatedCoefficientConjugateR17.exists_supported_conjugate
      C hBN hroot hgeo longest htwo hunramified hequal pin hproduct hcomm hG1 hG2
      J K hJ hK w v hw a ha rho hirr hcusp hpair hsign S0.val hS0 z hz
  obtain ⟨S, hS, hSp, hne, hval, hline⟩ :=
    CarterOriginalSupportLineR16.exists_normalized_support_line
      C hBN hproduct hroot (standardGeometry C hgeo) pin K hK rho' v' hp
      (orderOf v') (pow_orderOf_eq_one v')
  have hq : QuotientGroup.mk' (D.B.subgroupOf D.N)
      (a * C.lift v * a⁻¹) = v' := by
    rw [map_mul, map_mul, map_inv, ha, C.lift_quotient]
  have hsupp' : ∀ y x,
      (¬ ∃ p : C.parabolic b K, ∃ q : C.parabolic b K,
        x = (p : G) * C.representative v' * (q : G)) →
      (B (supportedUnit (C.parabolic b K)
        (inflate (C.parabolic b K) (C.levi K) (C.radical b K)
          le_sup_left le_sup_right (hgeo.full b K hK).disjoint
          (hgeo.full b K hK).product rho') y)).val x = 0 := by
    intro y x hx
    apply hsupp y x
    intro hx'
    exact hx ((CarterConjugateSupportCellR16.double_coset_lift_iff C
      (C.parabolic b K) (CarterRepresentativeDefectR15.torus_le_parabolic C K) (a * C.lift v * a⁻¹) v' hq x).mp hx')
  obtain ⟨c, hc⟩ := hline B hsupp'
  have hE : E ≠ 0 := coefficientThetaMap_ne_zero
    (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
    (hgeo.full b J hJ).disjoint (hgeo.full b J hJ).product rho
    (C.representative v)
    (CarterSourceFieldCharacterR15.representative_normalizes C hBN hroot J v hpair.1)
    S0 hS0 (CarterOriginalSupportR16.stable_overlap
      C hBN hproduct hroot (standardGeometry C hgeo) pin J hJ v hpair.1)
  have hlinear : E.toLinearMap ≠ 0 := by
    intro hh
    exact hE (Representation.IntertwiningMap.ext hh)
  have hz0 : z ≠ 0 := by
    intro hh
    have hcard : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact hcard (by simpa only [hh, zero_pow (by decide : 2 ≠ 0)] using hz.symm)
  have hscale : (((z ^ C.coxeter.length v : ℚ) : ℂ)) ≠ 0 := by
    exact_mod_cast pow_ne_zero (C.coxeter.length v) hz0
  have hBne : B.toLinearMap ≠ 0 := by
    intro hh
    apply (smul_ne_zero hscale hlinear)
    apply LinearMap.ext
    intro f
    have hf := LinearMap.congr_fun (hB.symm.trans hh) (e f)
    change e ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E (e.symm (e f)))) = 0 at hf
    have hcancel : e.symm (e f) = f := e.symm_apply_apply f
    have hf' : e ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E f)) = 0 :=
      (congrArg (fun y => e ((((z ^ C.coxeter.length v : ℚ) : ℂ) • E y)))
        hcancel).symm.trans hf
    exact e.toLinearEquiv.injective (hf'.trans (map_zero e).symm)
  refine ⟨hp, e, he, hi, S, hS, hSp, hne, c, ?_, ?_⟩
  · intro hc0
    apply hBne
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    have hf := congrArg (fun A => (A f).val x) hc
    change (B f).val x = c • _ at hf
    change (B f).val x = 0
    simpa only [hc0, zero_smul] using hf
  · exact hB.symm.trans (congrArg Representation.IntertwiningMap.toLinearMap hc)

end Feit.CarterAssociatedCoefficientScalarR17
