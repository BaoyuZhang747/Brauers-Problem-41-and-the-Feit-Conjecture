import Feit.CarterOriginalSupportBasisR17
import Feit.CarterOriginalWeylCellsR17

/-! The original cuspidal intertwining algebra has a support basis indexed by
the actual pair stabilizer, and its dimension is the cardinality of that
stabilizer. Cell coverage, separation, vanishing and support lines are proved. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalWeylBasisR17
open Representation CoinductionSupport CoinducedSupportEvaluationR16
open CoinducedDoubleCosetDecompositionR16 CarterOriginalCellVanishingR17
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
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
  (ρ : Representation ℂ (C.levi J) (Fin d → ℂ)) [IsIrreducible ρ]
  (hcusp : Cuspidal C J ρ)

include hBN hproduct hcomm hroot pin hcusp in
theorem exists_weyl_support_basis :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    ∃ B : Module.Basis {w : D.W // pairStabilizes C J ρ w} ℂ
      (CoinducedSupportBasisR17.End (C.parabolic b J) Z),
      ∀ (w : {w : D.W // pairStabilizes C J ρ w}) x v,
        cellOf (C.parabolic b J) x ≠ cellOf (C.parabolic b J) (C.representative w) →
        kernel (C.parabolic b J) Z (B w) x v = 0 := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨B, hB⟩ := CarterOriginalSupportBasisR17.exists_support_basis
    C hBN hproduct hcomm hroot hgeo pin J hJ ρ hcusp
  let e := CarterOriginalWeylCellsR17.cellEquiv C J ρ hBN hproduct hroot hJ
  refine ⟨B.reindex e.symm, ?_⟩
  intro w x v hx
  rw [Module.Basis.reindex_apply]
  exact hB (e w) x v hx

include hBN hproduct hcomm hroot pin hcusp in
theorem finrank_eq_card_stabilizer :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    Module.finrank ℂ (CoinducedSupportBasisR17.End (C.parabolic b J) Z) =
      Nat.card {w : D.W // pairStabilizes C J ρ w} := by
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  obtain ⟨B, _⟩ := exists_weyl_support_basis
    C hBN hproduct hcomm hroot hgeo pin J hJ ρ hcusp
  exact Module.finrank_eq_nat_card_basis B

end Feit.CarterOriginalWeylBasisR17
