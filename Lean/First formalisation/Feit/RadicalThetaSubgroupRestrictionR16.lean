import Feit.RadicalAverageTranslationR14

/-! Literal subgroup restriction of the same averaged translation.
The sum is reindexed through the actual subgroup inclusion equivalence. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.RadicalThetaSubgroupRestrictionR16
open RadicalAverageTranslationR14

variable {G k V : Type*} [Group G] [Fintype G] [Field k]
  [AddCommGroup V] [Module k V]
local instance subgroupFintype (H : Subgroup G) : Fintype H := Fintype.ofFinite _

theorem theta_subgroup_restrict (H L : Subgroup G) (hHL : H ≤ L)
    (n : L) (f : G → V) (x : G) (l : L) :
    theta (K := k) (H.subgroupOf L) n (fun y : L => f ((y : G) * x)) l =
      theta (K := k) H (n : G) f ((l : G) * x) := by
  rw [theta_apply, theta_apply,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHL).toEquiv]
  apply congrArg (fun v : V => (Nat.card H : k)⁻¹ • v)
  apply Fintype.sum_equiv (Subgroup.subgroupOfEquivOfLe hHL).toEquiv
  intro u
  change f (((n : G)⁻¹ * ((u : L) : G) * (l : G)) * x) =
    f ((n : G)⁻¹ * ((u : L) : G) * ((l : G) * x))
  rw [mul_assoc]

end Feit.RadicalThetaSubgroupRestrictionR16
