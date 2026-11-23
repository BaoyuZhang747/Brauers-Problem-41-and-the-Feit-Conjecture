import Feit.CarterOriginalCellGeneratorR17

/-! Every nonzero operator in an original stable support cell is the actual
coefficient average of a unit. This recovers coefficients from a chosen
support basis without changing its vectors or claiming cyclic normalization. -/
noncomputable section
namespace Feit.CarterOriginalSupportUnitR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16 CyclicIrreducibleExtension
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterCoefficientIntertwinerR15
open CarterCoefficientSupportR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]

include hproduct pin in
theorem exists_coefficient_unit (w : D.W) (hw : pairStabilizes C J rho w) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    ∀ A : IntertwiningMap (coind (C.parabolic b J).subtype Z)
      (coind (C.parabolic b J).subtype Z), A ≠ 0 →
      (∀ x v, cellOf (C.parabolic b J) x ≠
        cellOf (C.parabolic b J) (C.representative w) →
        kernel (C.parabolic b J) Z A x v = 0) →
      ∃ T : (Module.End ℂ (Fin d → ℂ))ˣ,
        ∃ hT : ∀ l v, T.val (rho (inverseLeviAction (C.levi J) (C.representative w)
          (representative_mem_normalizer C hBN hroot J rho w hw) l) v) = rho l (T.val v),
        A = coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
          le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
          rho (C.representative w)
          (representative_mem_normalizer C hBN hroot J rho w hw) T.val hT := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  intro Z A hne hs
  obtain ⟨S, hS, _, _, _, hline⟩ :=
    CarterOriginalSupportLineR16.exists_normalized_support_line
      C hBN hproduct hroot hgeo pin J hJ rho w hw (orderOf w) (pow_orderOf_eq_one w)
  obtain ⟨c, hc⟩ := hline A (by
    intro v x hx
    exact hs x v (fun he => hx ((cell_eq_iff (C.parabolic b J) x
      (C.representative w)).mp he)))
  have hc0 : c ≠ 0 := by
    intro hz
    apply hne
    simpa only [hz, zero_smul] using hc
  let T : (Module.End ℂ (Fin d → ℂ))ˣ := scalarUnit (Units.mk0 c hc0) * S
  have hval : T.val = c • S.val := by
    simp only [T, Units.val_mul, scalarUnit_coe, Units.val_mk0, smul_mul_assoc, one_mul]
  have hT : ∀ l v, T.val (rho (inverseLeviAction (C.levi J) (C.representative w)
      (representative_mem_normalizer C hBN hroot J rho w hw) l) v) = rho l (T.val v) := by
    intro l v
    rw [hval]
    simp only [LinearMap.smul_apply, hS, map_smul]
  refine ⟨T, hT, hc.trans ?_⟩
  exact (coefficientThetaMap_eq_smul (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    rho (C.representative w) (representative_mem_normalizer C hBN hroot J rho w hw)
    S.val hS T.val hT c hval).symm

end Feit.CarterOriginalSupportUnitR17
