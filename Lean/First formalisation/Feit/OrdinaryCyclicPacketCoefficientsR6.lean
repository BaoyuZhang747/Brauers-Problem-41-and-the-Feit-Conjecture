import Feit.OrdinaryCyclicPacketMatchingR6

/-! The entire actual induction coefficient matrix is the indicator of the
constructed packet matching. This also excludes any additional positive entry;
it does not merely select one entry equal to one. The same explicit all-twist
and selftwist-count obligations remain. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryCyclicPacketCoefficientsR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryCyclicPacketMatchingR6

variable {G : Type} [Group G] [Fintype G]
  (H N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (H ⧸ N.subgroupOf H)] (rho : Irr G) (psi : Irr H)
  [Fintype (G ⧸ N →* ℂˣ)]
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
  (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
    rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : H ⧸ N.subgroupOf H →* ℂˣ //
      psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))) = psi})
  (htwist : ∀ ell : G ⧸ N →* ℂˣ,
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction H (psi : H → ℂ)) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0)

local instance upperAction : MulAction H (Packet N rho) :=
  OrdinaryCyclicPacketActionR6.action N rho H.subtype
local instance lowerAction : MulAction H (Packet (N.subgroupOf H) psi) :=
  OrdinaryCyclicPacketActionR6.action (N.subgroupOf H) psi (MonoidHom.id H)

theorem entry_eq_indicator (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    entry H N rho psi chi beta =
      if matching H N rho psi cover hself htwist chi = beta then 1 else 0 := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  have hm : entry H N rho psi chi (matching H N rho psi cover hself htwist chi) = 1 := by
    have hh := matching_pairing_one H N rho psi cover hself htwist chi
    rw [← entry_cast] at hh
    exact_mod_cast hh
  by_cases he : matching H N rho psi cover hself htwist chi = beta
  · rw [if_pos he]
    rwa [he] at hm
  · rw [if_neg he]
    have hs := OrdinaryMultiplicityMatrixR6.row_sum_eq_one (entry H N rho psi)
      (entry_invariant H N rho psi) (total_eq_packet_card H N cover rho psi htwist) chi
    have hle : entry H N rho psi chi beta ≤ 1 := hs ▸
      Finset.single_le_sum (fun b _ => Nat.zero_le (entry H N rho psi chi b))
        (Finset.mem_univ beta)
    have hne : entry H N rho psi chi beta ≠ 1 := by
      intro hb
      exact he ((row_and_column_unique H N rho psi cover hself htwist).1 chi |>.unique hm hb)
    omega

theorem pairing_eq_indicator (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta.val (intersectionEquiv H N p))) =
      if matching H N rho psi cover hself htwist chi = beta then 1 else 0 := by
  rw [← entry_cast, entry_eq_indicator H N rho psi cover hself htwist]
  split_ifs <;> simp

theorem pairing_ne_zero_iff (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta.val (intersectionEquiv H N p))) ≠ 0 ↔
      matching H N rho psi cover hself htwist chi = beta := by
  rw [pairing_eq_indicator H N rho psi cover hself htwist]
  split_ifs <;> simp_all

end Feit.OrdinaryCyclicPacketCoefficientsR6
