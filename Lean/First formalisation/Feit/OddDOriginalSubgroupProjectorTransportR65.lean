import Feit.IsotypicStabilizerTraceR2
import Feit.VirtualFiberProductTransport

/-! Literal transport from U in G to U as a subgroup of N.
The representation acts on the SAME vector space and the character is pulled
back along the actual inclusion equivalence. No projector dimension is assumed. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.OddDOriginalSubgroupProjectorTransportR65
open IsotypicStabilizerTraceR2

variable {G V : Type} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The prescribed character on the literal subgroup of N. -/
def thetaInSubgroup (N U : Subgroup G) (hU : U ≤ N) (theta : Irr U) :
    Irr (U.subgroupOf N) :=
  VirtualFiberProduct.pullbackIrr (Subgroup.subgroupOfEquivOfLe hU) theta

/-- Equality of the actual projector endomorphisms on the SAME V. -/
theorem projector_eq (R : Representation ℂ G V)
    (N U : Subgroup G) (hU : U ≤ N) (theta : Irr U) :
    projector (R.comp N.subtype) (U.subgroupOf N) (thetaInSubgroup N U hU theta) =
      projector R U theta := by
  classical
  letI : Fintype U := Fintype.ofFinite U
  letI : Fintype (U.subgroupOf N) := Fintype.ofFinite (U.subgroupOf N)
  let e : U.subgroupOf N ≃* U := Subgroup.subgroupOfEquivOfLe hU
  have hcard : Nat.card (U.subgroupOf N) = Nat.card U := Nat.card_congr e.toEquiv
  have htheta (u : U.subgroupOf N) :
      thetaInSubgroup N U hU theta u = theta (e u) :=
    VirtualFiberProduct.pullbackIrr_apply e theta u
  have hcoeff :
      ((thetaInSubgroup N U hU theta).realization.representation.character 1 /
        (Nat.card (U.subgroupOf N) : ℂ)) =
      (theta.realization.representation.character 1 / (Nat.card U : ℂ)) := by
    change ((thetaInSubgroup N U hU theta).realization.character 1 /
      (Nat.card (U.subgroupOf N) : ℂ)) =
      (theta.realization.character 1 / (Nat.card U : ℂ))
    rw [(thetaInSubgroup N U hU theta).realization_character,
      theta.realization_character, htheta, map_one, hcard]
  have hsum :
      (∑ u : U.subgroupOf N,
        (thetaInSubgroup N U hU theta).realization.representation.character u⁻¹ •
          ((R.comp N.subtype).comp (U.subgroupOf N).subtype) u) =
      ∑ u : U, theta.realization.representation.character u⁻¹ •
        (R.comp U.subtype) u := by
    refine Fintype.sum_equiv e.toEquiv _ _ ?_
    intro u
    change (thetaInSubgroup N U hU theta).realization.character u⁻¹ •
      ((R.comp N.subtype).comp (U.subgroupOf N).subtype) u =
      theta.realization.character (e u)⁻¹ • (R.comp U.subtype) (e u)
    rw [(thetaInSubgroup N U hU theta).realization_character,
      theta.realization_character, htheta, map_inv]
    change theta (e u)⁻¹ • R (u.val.val) = theta (e u)⁻¹ • R (u.val.val)
    rfl
  unfold projector IsotypicCharacterProjectorR2.operator
  rw [hcoeff, hsum]

/-- The projector ranges are literally the same submodule of V. -/
theorem space_eq (R : Representation ℂ G V)
    (N U : Subgroup G) (hU : U ≤ N) (theta : Irr U) :
    space (R.comp N.subtype) (U.subgroupOf N) (thetaInSubgroup N U hU theta) =
      space R U theta := by
  unfold space
  rw [projector_eq R N U hU theta]

/-- Transport the dimension from N back to the regular ambient group. -/
theorem finrank_space_eq (R : Representation ℂ G V)
    (N U : Subgroup G) (hU : U ≤ N) (theta : Irr U) :
    Module.finrank ℂ
      (space (R.comp N.subtype) (U.subgroupOf N) (thetaInSubgroup N U hU theta)) =
      Module.finrank ℂ (space R U theta) := by
  rw [space_eq R N U hU theta]

end Feit.OddDOriginalSubgroupProjectorTransportR65
