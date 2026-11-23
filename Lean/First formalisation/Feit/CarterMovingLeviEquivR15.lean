import Feit.CarterMovingParabolicR15
import Feit.InductionTransport

/-! Literal restrictions of the same original Weyl representative.
The target index equalities only name its actual images; all subgroup
membership correspondences are derived from the root-group geometry. -/
noncomputable section
open scoped Classical
namespace Feit.CarterMovingLeviEquivR15
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterMovingRootGroupsR15 CarterMovingParabolicR15 CarterTransportedBaseR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

theorem conjugate_mem_iff (w : D.W) (A B : Subgroup G)
    (h : C.conjugate (C.representative w) A = B) (x : G) :
    MulAut.conj (C.representative w) x ∈ B ↔ x ∈ A := by
  change (MulAut.conj (C.representative w)).toMonoidHom x ∈ B ↔ x ∈ A
  simpa only [← h, RootCoordinates.conjugate] using (Subgroup.mem_map_iff_mem
    (f := (MulAut.conj (C.representative w)).toMonoidHom) (K := A) (x := x)
    (MulAut.conj (C.representative w)).injective)

variable {p : ℕ} (hBN : SplitBNAxioms C p)
  (hroot : RootTransporterCorrespondence C)

include hBN hroot in
theorem levi_mem_iff (w : D.W) (J J' : Finset I)
    (hJ : C.imageSimple w J = J') (x : G) :
    MulAut.conj (C.representative w) x ∈ C.levi J' ↔ x ∈ C.levi J := by
  apply conjugate_mem_iff C
  rw [levi_conjugate C hBN hroot, hJ]

def leviEquiv (w : D.W) (J J' : Finset I) (hJ : C.imageSimple w J = J') :
    C.levi J ≃* C.levi J' :=
  InductionTransport.subgroupEquiv (MulAut.conj (C.representative w)) _ _
    (levi_mem_iff C hBN hroot w J J' hJ)

theorem leviEquiv_val (w : D.W) (J J' : Finset I) (hJ : C.imageSimple w J = J')
    (l : C.levi J) :
    (leviEquiv C hBN hroot w J J' hJ l : G) =
      MulAut.conj (C.representative w) (l : G) := rfl

include hBN hroot in
theorem localParabolic_mem_iff (w : D.W) (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K') (x : G) :
    MulAut.conj (C.representative w) x ∈ localParabolic C (movedBase C w base) J' K' ↔
      x ∈ localParabolic C base J K := by
  apply conjugate_mem_iff C
  rw [localParabolic_conjugate C hBN hroot, hJ, hK]

include hBN hroot in
theorem localRadical_mem_iff (w : D.W) (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K') (x : G) :
    MulAut.conj (C.representative w) x ∈ localRadical C (movedBase C w base) J' K' ↔
      x ∈ localRadical C base J K := by
  apply conjugate_mem_iff C
  rw [localRadical_conjugate C hBN hroot, hJ, hK]

theorem localSubgroup_mem_iff (w : D.W) (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K') (x : C.levi K) :
    leviEquiv C hBN hroot w K K' hK x ∈
      (localParabolic C (movedBase C w base) J' K').subgroupOf (C.levi K') ↔
      x ∈ (localParabolic C base J K).subgroupOf (C.levi K) :=
  localParabolic_mem_iff C hBN hroot w base J J' K K' hJ hK (x : G)

def localSubgroupEquiv (w : D.W) (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K') :
    (localParabolic C base J K).subgroupOf (C.levi K) ≃*
      (localParabolic C (movedBase C w base) J' K').subgroupOf (C.levi K') :=
  InductionTransport.subgroupEquiv (leviEquiv C hBN hroot w K K' hK) _ _
    (localSubgroup_mem_iff C hBN hroot w base J J' K K' hJ hK)

theorem localSubgroup_inclusion (w : D.W) (base : P.Base) (J J' K K' : Finset I)
    (hJ : C.imageSimple w J = J') (hK : C.imageSimple w K = K')
    (x : (localParabolic C base J K).subgroupOf (C.levi K)) :
    localInclusion C (movedBase C w base) J' K'
      (localSubgroupEquiv C hBN hroot w base J J' K K' hJ hK x) =
    InductionTransport.subgroupEquiv (MulAut.conj (C.representative w)) _ _
      (localParabolic_mem_iff C hBN hroot w base J J' K K' hJ hK)
      (localInclusion C base J K x) :=
  Subtype.ext rfl

end Feit.CarterMovingLeviEquivR15
