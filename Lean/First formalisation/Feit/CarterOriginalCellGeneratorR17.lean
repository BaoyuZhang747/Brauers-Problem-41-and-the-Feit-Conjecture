import Feit.CarterOriginalSupportLineR16
import Feit.CoinducedDoubleCosetDecompositionR16

/-! An actual nonzero generator of the original stable-pair support cell.
The coefficient operator and its spanning property are constructed from the
original representation, rather than supplied as support-basis assumptions. -/
noncomputable section
namespace Feit.CarterOriginalCellGeneratorR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16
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
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible ρ]

include hBN hproduct hroot pin in
theorem exists_cell_generator (w : D.W) (hpair : pairStabilizes C J ρ w) :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    let R := coind (C.parabolic b J).subtype Z
    ∃ T : IntertwiningMap R R, T ≠ 0 ∧
      (∀ x v, cellOf (C.parabolic b J) x ≠
        cellOf (C.parabolic b J) (C.representative w) →
        kernel (C.parabolic b J) Z T x v = 0) ∧
      ∀ A : IntertwiningMap R R,
        (∀ x v, cellOf (C.parabolic b J) x ≠
          cellOf (C.parabolic b J) (C.representative w) →
          kernel (C.parabolic b J) Z A x v = 0) →
        ∃ c : ℂ, A = c • T := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨S, hS, _, hne, _, hline⟩ :=
    CarterOriginalSupportLineR16.exists_normalized_support_line
      C hBN hproduct hroot hgeo pin J hJ ρ w hpair
      (orderOf w) (pow_orderOf_eq_one w)
  refine ⟨coefficientThetaMap (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product
    ρ (C.representative w)
    (representative_mem_normalizer C hBN hroot J ρ w hpair) S.val hS, hne, ?_, ?_⟩
  · intro x v hx
    exact CarterCoefficientDoubleCosetSupportR15.coefficientThetaMap_supportedUnit_eq_zero
      (C.parabolic b J) (C.levi J) (C.radical b J) le_sup_left le_sup_right
      (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ (C.representative w)
      (representative_mem_normalizer C hBN hroot J ρ w hpair) S.val hS v x
      (fun h => hx ((cell_eq_iff (C.parabolic b J) x (C.representative w)).mpr h))
  · intro A hA
    apply hline A
    intro v x hx
    exact hA x v (fun h => hx ((cell_eq_iff (C.parabolic b J) x (C.representative w)).mp h))

end Feit.CarterOriginalCellGeneratorR17
