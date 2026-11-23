import Feit.CarterFieldSubgroupStabilityR14
import Feit.InductionTransport

/-! Literal restrictions of the original field automorphism. Every subgroup
stability proof comes from its action on the original root parameters. -/
noncomputable section
namespace Feit.CarterSplitRootCarrierR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} {C : RootCoordinates P b D}
  {k : Type*} [Field k] [Fintype k] {pin : SplitFieldPinning C k}
  (F : FieldAction C pin)

namespace FieldAction

theorem stable_mem_iff (A : Subgroup G) (hA : A.map F.phi.toMonoidHom = A) (x : G) :
    F.phi x ∈ A ↔ x ∈ A := by
  change F.phi.toMonoidHom x ∈ A ↔ x ∈ A
  simpa only [hA] using
    (Subgroup.mem_map_iff_mem (f := F.phi.toMonoidHom) (K := A) (x := x) F.phi.injective)

theorem levi_mem_iff (J : Finset I) (x : G) :
    F.phi x ∈ C.levi J ↔ x ∈ C.levi J :=
  F.stable_mem_iff _ (F.levi_map J) x

theorem parabolic_mem_iff (base : P.Base) (J : Finset I) (x : G) :
    F.phi x ∈ C.parabolic base J ↔ x ∈ C.parabolic base J :=
  F.stable_mem_iff _ (F.parabolic_map base J) x

theorem localParabolic_mem_iff (base : P.Base) (J K : Finset I) (x : G) :
    F.phi x ∈ localParabolic C base J K ↔ x ∈ localParabolic C base J K :=
  F.stable_mem_iff _ (F.localParabolic_map base J K) x

def phiLevi (J : Finset I) : MulAut (C.levi J) :=
  InductionTransport.subgroupEquiv F.phi _ _ (F.levi_mem_iff J)

def phiParabolic (base : P.Base) (J : Finset I) : MulAut (C.parabolic base J) :=
  InductionTransport.subgroupEquiv F.phi _ _ (F.parabolic_mem_iff base J)

def phiLocalParabolic (base : P.Base) (J K : Finset I) :
    MulAut (localParabolic C base J K) :=
  InductionTransport.subgroupEquiv F.phi _ _ (F.localParabolic_mem_iff base J K)

theorem phiLevi_val (J : Finset I) (l : C.levi J) :
    (F.phiLevi J l : G) = F.phi (l : G) := rfl

theorem phiLevi_symm_val (J : Finset I) (l : C.levi J) :
    ((F.phiLevi J).symm l : G) = F.phi.symm (l : G) := rfl

theorem phiParabolic_val (base : P.Base) (J : Finset I) (p : C.parabolic base J) :
    (F.phiParabolic base J p : G) = F.phi (p : G) := rfl

theorem phiLocalParabolic_val (base : P.Base) (J K : Finset I)
    (p : localParabolic C base J K) :
    (F.phiLocalParabolic base J K p : G) = F.phi (p : G) := rfl

theorem localSubgroup_mem_iff (base : P.Base) (J K : Finset I) (x : C.levi K) :
    F.phiLevi K x ∈ (localParabolic C base J K).subgroupOf (C.levi K) ↔
      x ∈ (localParabolic C base J K).subgroupOf (C.levi K) :=
  F.localParabolic_mem_iff base J K (x : G)

def phiLocalSubgroup (base : P.Base) (J K : Finset I) :
    MulAut ((localParabolic C base J K).subgroupOf (C.levi K)) :=
  InductionTransport.subgroupEquiv (F.phiLevi K) _ _ (F.localSubgroup_mem_iff base J K)

theorem phiLocalSubgroup_inclusion (base : P.Base) (J K : Finset I)
    (x : (localParabolic C base J K).subgroupOf (C.levi K)) :
    localInclusion C base J K (F.phiLocalSubgroup base J K x) =
      F.phiLocalParabolic base J K (localInclusion C base J K x) :=
  Subtype.ext rfl

end FieldAction
end Feit.CarterSplitRootCarrierR14
