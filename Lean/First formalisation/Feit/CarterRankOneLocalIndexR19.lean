import Feit.CarterBruhatCellCardinalityR19
import Feit.CarterRankOneBruhatCellsR19
import Feit.CarterPositiveLeviIntersectionR15
import Mathlib.Logic.Equiv.Set

/-! The actual principal rank-one local parabolic has index |k|+1.
Count the two original Borel cells, then cancel the common radical in the
actual global and local Levi decompositions. -/
noncomputable section
open scoped Classical
namespace Feit.CarterRankOneLocalIndexR19
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPositiveLeviUR15 CarterBruhatCellCardinalityR19

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p)

include hBN in
theorem borel_card : Nat.card D.T * Nat.card D.U = Nat.card D.B := by
  have hc := (ParabolicLeviProjectionR13.complement D.B D.T D.U
    inf_le_left hBN.U_le_B (by rw [inf_comm]; exact hBN.split_disjoint)
    (CarterBorelProjectionR15.torus_first_factor C hBN)).card_mul_card
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
      (show D.T ≤ D.B from inf_le_left)).toEquiv,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBN.U_le_B).toEquiv] at hc
  exact hc

variable (hproduct : ReducedWordProduct C) (hroot : RootTransporterCorrespondence C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)
  (hgeo : StandardLeviSplits C) (hG1 : FullToReducedGeometry C)

include hBN hproduct hroot pin hgeo hG1 in
theorem parabolic_card (i : b.support) :
    Nat.card (C.parabolic b {i.val}) = Nat.card D.B * (Fintype.card k + 1) := by
  have he : (C.parabolic b {i.val} : Set G) =
      (D.B : Set G) ∪ C.doubleCoset (C.representative (C.coxeter.simple i)) := by
    ext g
    exact CarterRankOneBruhatCellsR19.mem_parabolic_iff
      C hBN hproduct hroot pin hgeo i g
  calc
    Nat.card (C.parabolic b {i.val}) =
        Nat.card (D.B ⊕ C.doubleCoset (C.representative (C.coxeter.simple i))) :=
      Nat.card_congr ((Equiv.setCongr he).trans (Equiv.Set.union
        (CarterRankOneBruhatCellsR19.disjoint_cells C hBN i)))
    _ = Nat.card D.B * (Fintype.card k + 1) := by
      rw [Nat.card_sum, cell_card C hBN hproduct pin hG1,
        C.coxeter.length_simple, pow_one, Nat.mul_add, Nat.mul_one]
      omega

include hBN hproduct hroot pin hgeo hG1 in
theorem local_index (i : b.support) :
    ((localParabolic C b ∅ {i.val}).subgroupOf (C.levi {i.val})).index =
      Fintype.card k + 1 := by
  have hK : ({i.val} : Finset I) ⊆ b.support := by
    intro a ha
    simpa only [Finset.mem_singleton.mp ha] using i.property
  have hR : localRadical C b ∅ {i.val} = positiveLeviU C {i.val} := by
    change C.radical b ∅ ⊓ C.levi {i.val} = _
    rw [radical_empty C hBN hproduct]
    exact (CarterPositiveLeviIntersectionR15.positiveLeviU_eq_U_inf_levi
      C hBN hproduct hgeo {i.val} hK).symm
  have hlocal := split_card (C.levi ∅) (localRadical C b ∅ {i.val})
    (hgeo.local_split ∅ {i.val} (Finset.empty_subset _) hK)
  change Nat.card (C.levi ∅) * Nat.card (localRadical C b ∅ {i.val}) =
    Nat.card (localParabolic C b ∅ {i.val}) at hlocal
  rw [CarterTorusPCoreR15.levi_empty C, hR] at hlocal
  have hpos := positiveLeviU_card_mul_radical C hBN hproduct hgeo {i.val} hK
  have hB : Nat.card (localParabolic C b ∅ {i.val}) *
      Nat.card (C.radical b {i.val}) = Nat.card D.B := by
    rw [← hlocal, Nat.mul_assoc, hpos, borel_card C hBN]
  have hfull := split_card (C.levi {i.val}) (C.radical b {i.val})
    (hgeo.full {i.val} hK)
  change Nat.card (C.levi {i.val}) * Nat.card (C.radical b {i.val}) =
    Nat.card (C.parabolic b {i.val}) at hfull
  have hL : Nat.card (C.levi {i.val}) =
      Nat.card (localParabolic C b ∅ {i.val}) * (Fintype.card k + 1) := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < Nat.card (C.radical b {i.val}) from Nat.card_pos)
    calc
      Nat.card (C.radical b {i.val}) * Nat.card (C.levi {i.val}) =
          Nat.card (C.parabolic b {i.val}) := by rw [Nat.mul_comm, hfull]
      _ = Nat.card D.B * (Fintype.card k + 1) :=
        parabolic_card C hBN hproduct hroot pin hgeo hG1 i
      _ = Nat.card (C.radical b {i.val}) *
          (Nat.card (localParabolic C b ∅ {i.val}) * (Fintype.card k + 1)) := by
        rw [← hB]
        ac_rfl
  have hindex := ((localParabolic C b ∅ {i.val}).subgroupOf
    (C.levi {i.val})).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
    (hgeo.local_le ∅ {i.val} (Finset.empty_subset _) hK)).toEquiv] at hindex
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hindex.trans hL)

end Feit.CarterRankOneLocalIndexR19
