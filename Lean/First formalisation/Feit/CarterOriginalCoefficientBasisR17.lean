import Feit.CarterOriginalWeylBasisR17
import Feit.CarterOriginalSupportUnitR17

/-! The actual Weyl-indexed basis has invertible lower coefficients at every
chosen representative. The basis vectors and original induced carrier are
retained exactly; these coefficients need not be coherently normalized. -/
noncomputable section
namespace Feit.CarterOriginalCoefficientBasisR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterCoefficientIntertwinerR15 CarterPairCoefficientR15
open ParabolicLeviProjectionR13

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hcomm : OrderedCommutators C) (hroot : RootTransporterCorrespondence C)
  (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  {d : ℕ} (J : Finset I) (hJ : J ⊆ b.support)
  (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible rho]
  (hcusp : Cuspidal C J rho)

include hproduct hcomm pin hcusp in
theorem exists_coefficient_basis :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product rho
    ∃ B : Module.Basis {w : D.W // pairStabilizes C J rho w} ℂ
      (CoinducedSupportBasisR17.End (C.parabolic b J) Z),
      (∀ (w : {w : D.W // pairStabilizes C J rho w}) x v,
        cellOf (C.parabolic b J) x ≠ cellOf (C.parabolic b J) (C.representative w) →
          kernel (C.parabolic b J) Z (B w) x v = 0) ∧
      ∀ w : {w : D.W // pairStabilizes C J rho w},
        ∃ T : (Module.End ℂ (Fin d → ℂ))ˣ,
          ∃ hT : ∀ l v, T.val (rho (inverseLeviAction (C.levi J) (C.representative w)
            (representative_mem_normalizer C hBN hroot J rho w w.property) l) v) =
              rho l (T.val v),
          B w = coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
            le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
            rho (C.representative w)
            (representative_mem_normalizer C hBN hroot J rho w w.property) T.val hT := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨B, hs⟩ := CarterOriginalWeylBasisR17.exists_weyl_support_basis
    C hBN hproduct hcomm hroot hgeo pin J hJ rho hcusp
  refine ⟨B, hs, ?_⟩
  intro w
  exact CarterOriginalSupportUnitR17.exists_coefficient_unit
    C hBN hproduct hroot hgeo pin J hJ rho w w.property (B w) (B.ne_zero w) (hs w)

end Feit.CarterOriginalCoefficientBasisR17
