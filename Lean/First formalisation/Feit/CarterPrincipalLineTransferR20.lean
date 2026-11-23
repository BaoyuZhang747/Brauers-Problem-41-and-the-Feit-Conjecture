import Feit.CarterPrincipalLineFusionR20
import Feit.SubgroupLineTransferR21

/-! The transfer of the SAME original principal line restricts to its
|k|+1 power. Fusion and the index are derived from original geometry.
No coprimality, finite-field degree dictionary, or line extension is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.CarterPrincipalLineTransferR20
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterPrincipalLineFusionR20

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  {p : ℕ} (hBN : SplitBNAxioms C p) (hproduct : ReducedWordProduct C)
  (hroot : RootTransporterCorrespondence C) (hgeo : StandardLeviSplits C)
  {k : Type*} [Field k] [Fintype k] (pin : SplitFieldPinning C k)

include hBN hproduct in
theorem empty_parabolic_le (i : b.support) :
    C.parabolic b ∅ ≤ C.parabolic b {i.val} := by
  rw [parabolic_empty C hBN hproduct]
  exact CarterDistinguishedGroupCellsR17.B_le_parabolic C hBN hproduct {i.val}

def restrictedLine (i : b.support) (lam : C.levi ∅ →* ℂˣ) :
    (C.parabolic b ∅).subgroupOf (C.parabolic b {i.val}) →* ℂˣ :=
  (borelLine C hgeo lam).comp
    (Subgroup.subgroupOfEquivOfLe (empty_parabolic_le C hBN hproduct i)).toMonoidHom

def transferLine (i : b.support) (lam : C.levi ∅ →* ℂˣ) :
    C.parabolic b {i.val} →* ℂˣ :=
  (restrictedLine C hBN hproduct hgeo i lam).transfer

variable (hG1 : FullToReducedGeometry C)

include hBN hproduct hroot pin hgeo hG1 in
theorem borel_index (i : b.support) :
    ((C.parabolic b ∅).subgroupOf (C.parabolic b {i.val})).index =
      Fintype.card k + 1 := by
  let H := (C.parabolic b ∅).subgroupOf (C.parabolic b {i.val})
  have hcard : Nat.card H = Nat.card D.B := by
    have hc := Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (empty_parabolic_le C hBN hproduct i)).toEquiv
    simpa only [H, parabolic_empty C hBN hproduct] using hc
  have hi := H.card_mul_index
  rw [hcard, CarterRankOneLocalIndexR19.parabolic_card
    C hBN hproduct hroot pin hgeo hG1 i] at hi
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hi

include hBN hproduct hroot pin hG1 in
theorem transferLine_restriction (i : b.support) (lam : C.levi ∅ →* ℂˣ)
    (hpair : pairStabilizes C ∅ (linearCharacterRepresentation lam)
      (C.coxeter.simple i)) (x : C.parabolic b ∅) :
    transferLine C hBN hproduct hgeo i lam
      (Subgroup.inclusion (empty_parabolic_le C hBN hproduct i) x) =
        borelLine C hgeo lam x ^ (Fintype.card k + 1) := by
  have ht := SubgroupLineTransferR21.inclusion_restriction
    (C.parabolic b ∅) (C.parabolic b {i.val})
    (empty_parabolic_le C hBN hproduct i) (borelLine C hgeo lam)
    (simple_parabolic_fusion C hBN hproduct hroot hgeo pin lam i hpair) x
  rw [borel_index C hBN hproduct hroot hgeo pin hG1 i] at ht
  simpa only [transferLine, restrictedLine] using ht

end Feit.CarterPrincipalLineTransferR20
