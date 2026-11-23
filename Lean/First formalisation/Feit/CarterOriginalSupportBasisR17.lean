import Feit.CarterOriginalCellGeneratorR17
import Feit.CarterOriginalCellVanishingR17
import Feit.CoinducedSupportBasisR17

/-! A basis of the original cuspidal coinduced endomorphism algebra indexed
by its actual retained double cosets. Both the surviving one-dimensional
lines and vanishing of every discarded cell are derived internally. -/
noncomputable section
open scoped Classical
namespace Feit.CarterOriginalSupportBasisR17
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
theorem exists_support_basis :
    letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
      (hgeo.full J hJ).normal
    let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
      le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
    let s := Finset.univ.filter (retained C J ρ)
    ∃ B : Module.Basis s ℂ (CoinducedSupportBasisR17.End (C.parabolic b J) Z),
      ∀ (i : s) x v, cellOf (C.parabolic b J) x ≠ (i : Cell (C.parabolic b J)) →
        kernel (C.parabolic b J) Z (B i) x v = 0 := by
  classical
  letI : ((C.radical b J).subgroupOf (C.parabolic b J)).Normal :=
    (hgeo.full J hJ).normal
  let Z := inflate (C.parabolic b J) (C.levi J) (C.radical b J)
    le_sup_left le_sup_right (hgeo.full J hJ).disjoint (hgeo.full J hJ).product ρ
  let s := Finset.univ.filter (retained C J ρ)
  have hg (i : s) : ∃ T : CoinducedSupportBasisR17.End (C.parabolic b J) Z,
      T ≠ 0 ∧
      (∀ x v, cellOf (C.parabolic b J) x ≠ (i : Cell (C.parabolic b J)) →
        kernel (C.parabolic b J) Z T x v = 0) ∧
      ∀ A : CoinducedSupportBasisR17.End (C.parabolic b J) Z,
        (∀ x v, cellOf (C.parabolic b J) x ≠ (i : Cell (C.parabolic b J)) →
          kernel (C.parabolic b J) Z A x v = 0) → ∃ c : ℂ, A = c • T := by
    have hi : retained C J ρ (i : Cell (C.parabolic b J)) :=
      (Finset.mem_filter.mp i.property).2
    obtain ⟨w, hp, hw⟩ := hi
    obtain ⟨T, hne, hs, hl⟩ := CarterOriginalCellGeneratorR17.exists_cell_generator
      C hBN hproduct hroot hgeo pin J hJ ρ w hp
    refine ⟨T, hne, ?_, ?_⟩
    · simpa only [hw] using hs
    · simpa only [hw] using hl
  choose T hne hs hl using hg
  have hz (c : Cell (C.parabolic b J)) (hc : c ∉ s)
      (A : CoinducedSupportBasisR17.End (C.parabolic b J) Z) :
      component (C.parabolic b J) Z c A = 0 := by
    apply component_eq_zero_of_not_retained C J ρ hBN hproduct hcomm hroot hgeo pin hJ hcusp c
    · intro h
      exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
  refine ⟨CoinducedSupportBasisR17.basis (C.parabolic b J) Z s T hne hs hl hz, ?_⟩
  intro i x v hx
  rw [CoinducedSupportBasisR17.basis_apply]
  exact hs i x v hx

end Feit.CarterOriginalSupportBasisR17
