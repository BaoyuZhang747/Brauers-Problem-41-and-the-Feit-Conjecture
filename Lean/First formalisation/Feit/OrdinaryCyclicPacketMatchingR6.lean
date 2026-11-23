import Feit.OrdinaryInductionPacketTotalR6
import Feit.OrdinaryCyclicPacketActionR6

/-! Actual cyclic restriction packets are matched by their induction entries.
The hypotheses are the product cover, equality of actual selftwist counts,
and the literal all-twist zero/one formula. Transitivity, invariant natural
entries, total, row/column sums and the bijection are derived. None is an
assumed marked-label correspondence or a published branching input. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryCyclicPacketMatchingR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6

variable {G : Type} [Group G] [Fintype G]
  (H N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (H ⧸ N.subgroupOf H)] (rho : Irr G) (psi : Irr H)

def lowerInclusion : N.subgroupOf H →* N where
  toFun p := ⟨p.val.val, p.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [N.Normal] [IsCyclic (G ⧸ N)] [IsCyclic (H ⧸ N.subgroupOf H)] in
theorem entry_restriction (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    (entry H N rho psi chi beta : ℂ) = characterInnerProduct
      (beta.val : N.subgroupOf H → ℂ) (fun p => chi.val (lowerInclusion H N p)) := by
  have he := VirtualFiberProduct.pairing_comp_equiv (intersectionEquiv H N)
    (beta.val : N.subgroupOf H → ℂ) (fun p => chi.val (lowerInclusion H N p))
  have hd := characterInnerProduct_eq_finrank
    (beta.val.realization.representation.comp (intersectionEquiv H N).toMonoidHom)
    (chi.val.realization.representation.comp (H.subgroupOf N).subtype)
  change characterInnerProduct (beta.val.realization.character ∘ intersectionEquiv H N)
    (chi.val.realization.character ∘ (H.subgroupOf N).subtype) =
      (entry H N rho psi chi beta : ℂ) at hd
  rw [Irr.realization_character, Irr.realization_character] at hd
  exact hd.symm.trans he

local instance upperAction : MulAction H (Packet N rho) :=
  OrdinaryCyclicPacketActionR6.action N rho H.subtype
local instance lowerAction : MulAction H (Packet (N.subgroupOf H) psi) :=
  OrdinaryCyclicPacketActionR6.action (N.subgroupOf H) psi (MonoidHom.id H)

theorem entry_invariant (h : H) (chi : Packet N rho)
    (beta : Packet (N.subgroupOf H) psi) :
    entry H N rho psi (h • chi) (h • beta) = entry H N rho psi chi beta := by
  apply Nat.cast_injective (R := ℂ)
  rw [entry_restriction, entry_restriction]
  change characterInnerProduct
    (Irr.automorphism (MulAut.conjNormal h) beta.val : N.subgroupOf H → ℂ)
    (fun p => Irr.automorphism (MulAut.conjNormal (h : G)) chi.val
      (lowerInclusion H N p)) = _
  simp only [Irr.automorphism_apply]
  rw [show (Irr.automorphism (MulAut.conjNormal h) beta.val : N.subgroupOf H → ℂ) =
    (fun p => beta.val ((MulAut.conjNormal h).symm p)) from
      funext (Irr.automorphism_apply _ _)]
  exact VirtualFiberProduct.pairing_comp_equiv (MulAut.conjNormal h).symm
    (beta.val : N.subgroupOf H → ℂ) (fun p => chi.val (lowerInclusion H N p))

theorem packet_card_eq
    (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
      rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
      Nat.card {ell : H ⧸ N.subgroupOf H →* ℂˣ //
        psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))) = psi}) :
    Fintype.card (Packet N rho) = Fintype.card (Packet (N.subgroupOf H) psi) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact (CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card N rho).trans
    (hself.trans (CyclicRestrictionCountsR4.constituents_card_eq_selftwists_card
      (N.subgroupOf H) psi).symm)

variable [Fintype (G ⧸ N →* ℂˣ)]
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
  (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
    rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : H ⧸ N.subgroupOf H →* ℂˣ //
      psi.twist (ell.comp (QuotientGroup.mk' (N.subgroupOf H))) = psi})
  (htwist : ∀ ell : G ⧸ N →* ℂˣ,
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction H (psi : H → ℂ)) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0)

include cover hself htwist in
theorem row_and_column_unique :
    (∀ chi : Packet N rho, ∃! beta : Packet (N.subgroupOf H) psi,
      entry H N rho psi chi beta = 1) ∧
    (∀ beta : Packet (N.subgroupOf H) psi, ∃! chi : Packet N rho,
      entry H N rho psi chi beta = 1) := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  letI : MulAction.IsPretransitive H (Packet (N.subgroupOf H) psi) :=
    OrdinaryCyclicPacketActionR6.pretransitive (N.subgroupOf H) psi (MonoidHom.id H)
      (fun h => ⟨1,h,by simp⟩)
  exact ⟨OrdinaryMultiplicityMatrixR6.unique_in_each_row (entry H N rho psi)
      (entry_invariant H N rho psi) (total_eq_packet_card H N cover rho psi htwist),
    OrdinaryMultiplicityMatrixR6.unique_in_each_column (entry H N rho psi)
      (entry_invariant H N rho psi) (packet_card_eq H N rho psi hself)
      (total_eq_packet_card H N cover rho psi htwist)⟩

/-- The matching belongs to the literal upper and lower restriction packets. -/
def matching : Packet N rho ≃ Packet (N.subgroupOf H) psi := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  letI : MulAction.IsPretransitive H (Packet (N.subgroupOf H) psi) :=
    OrdinaryCyclicPacketActionR6.pretransitive (N.subgroupOf H) psi (MonoidHom.id H)
      (fun h => ⟨1,h,by simp⟩)
  exact OrdinaryMultiplicityMatrixR6.matching (entry H N rho psi)
    (entry_invariant H N rho psi) (packet_card_eq H N rho psi hself)
    (total_eq_packet_card H N cover rho psi htwist)

theorem matching_pairing_one (chi : Packet N rho) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => (matching H N rho psi cover hself htwist chi).val
          (intersectionEquiv H N p))) = 1 := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  letI : MulAction.IsPretransitive H (Packet (N.subgroupOf H) psi) :=
    OrdinaryCyclicPacketActionR6.pretransitive (N.subgroupOf H) psi (MonoidHom.id H)
      (fun h => ⟨1,h,by simp⟩)
  rw [← entry_cast]
  have he : entry H N rho psi chi (matching H N rho psi cover hself htwist chi) = 1 := by
    exact OrdinaryMultiplicityMatrixR6.matching_entry _ _ _ _ chi
  simp only [he, Nat.cast_one]

end Feit.OrdinaryCyclicPacketMatchingR6
