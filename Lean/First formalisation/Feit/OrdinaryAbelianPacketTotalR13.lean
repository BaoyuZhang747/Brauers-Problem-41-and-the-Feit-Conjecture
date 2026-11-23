import Feit.OrdinaryRestrictionMatrixTotalR12
import Feit.OrdinaryAbelianCharacterLinesR12

/-! The literal Irr(A)-indexed total in `cla:packet-incidence` yields the
total of the actual induction matrix. The quotient is only abelian.
Original subgroup/character expansions are retained; the parabolic
inflation identifications are separate subsequent applications. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryAbelianPacketTotalR13
open OrdinaryInductionPacketTotalR6 OrdinaryMultiplicityMatrixR6

variable {G : Type} [Group G] [Fintype G] (H N : Subgroup G)
  [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]

theorem total_eq_card {I J : Type*} [Fintype I] [Fintype J]
    (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
    (rho : Irr G) (psi : Irr H) (chi : I → Irr N)
    (beta : J → Irr (N.subgroupOf H))
    (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
    (hpsi : ∀ c : N.subgroupOf H, psi c.val = ∑ j, beta j c)
    (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
      (fun g => tau (QuotientGroup.mk' N g) * rho g)
      (inducedCharacterFunction H (psi : H → ℂ))) = (Fintype.card I : ℂ)) :
    (∑ i, ∑ j, multiplicity (H.subgroupOf N)
      (intersectionEquiv H N).toMonoidHom (chi i) (beta j)) = Fintype.card I := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum]
  rw [OrdinaryRestrictionMatrixTotalR12.total_cast_eq_restricted_pairing
    H N cover rho psi chi beta hrho hpsi]
  rw [← OrdinaryAbelianCharacterLinesR12.sum_quotient_irr_twist_pairing N]
  exact htotal

end Feit.OrdinaryAbelianPacketTotalR13
