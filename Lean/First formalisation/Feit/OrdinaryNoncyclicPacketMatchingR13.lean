import Feit.OrdinaryCyclicPacketMatchingR6

/-! Matching of actual restriction packets from their actual matrix total.
The intermediate cardinal and total hypotheses are supplied by explicit
restriction expansions and the abelian quotient calculation in the consumer.
No cyclic quotient, chosen action, row sum or matching is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryNoncyclicPacketMatchingR13
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6

variable {G : Type} [Group G] [Fintype G]
  (H N : Subgroup G) [N.Normal] (rho : Irr G) (psi : Irr H)

local instance upperAction : MulAction H (Packet N rho) :=
  OrdinaryCyclicPacketActionR6.action N rho H.subtype
local instance lowerAction : MulAction H (Packet (N.subgroupOf H) psi) :=
  OrdinaryCyclicPacketActionR6.action (N.subgroupOf H) psi (MonoidHom.id H)

theorem entry_invariant (h : H) (chi : Packet N rho)
    (beta : Packet (N.subgroupOf H) psi) :
    entry H N rho psi (h • chi) (h • beta) = entry H N rho psi chi beta := by
  apply Nat.cast_injective (R := ℂ)
  rw [OrdinaryCyclicPacketMatchingR6.entry_restriction,
    OrdinaryCyclicPacketMatchingR6.entry_restriction]
  change characterInnerProduct
    (Irr.automorphism (MulAut.conjNormal h) beta.val : N.subgroupOf H → ℂ)
    (fun p => Irr.automorphism (MulAut.conjNormal (h : G)) chi.val
      (OrdinaryCyclicPacketMatchingR6.lowerInclusion H N p)) = _
  simp only [Irr.automorphism_apply]
  rw [show (Irr.automorphism (MulAut.conjNormal h) beta.val : N.subgroupOf H → ℂ) =
    (fun p => beta.val ((MulAut.conjNormal h).symm p)) from
      funext (Irr.automorphism_apply _ _)]
  exact VirtualFiberProduct.pairing_comp_equiv (MulAut.conjNormal h).symm
    (beta.val : N.subgroupOf H → ℂ)
    (fun p => chi.val (OrdinaryCyclicPacketMatchingR6.lowerInclusion H N p))

omit [N.Normal] in
theorem entry_cast (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    (entry H N rho psi chi beta : ℂ) = characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta.val (intersectionEquiv H N p))) :=
  OrdinaryMultiplicityMatrixR6.multiplicity_cast (H.subgroupOf N)
    (intersectionEquiv H N).toMonoidHom chi.val beta.val

variable
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
  (hcard : Fintype.card (Packet N rho) = Fintype.card (Packet (N.subgroupOf H) psi))
  (htotal : (∑ chi : Packet N rho, ∑ beta : Packet (N.subgroupOf H) psi,
    entry H N rho psi chi beta) = Fintype.card (Packet N rho))

def matching : Packet N rho ≃ Packet (N.subgroupOf H) psi := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  letI : MulAction.IsPretransitive H (Packet (N.subgroupOf H) psi) :=
    OrdinaryCyclicPacketActionR6.pretransitive (N.subgroupOf H) psi (MonoidHom.id H)
      (fun h => ⟨1, h, by simp⟩)
  exact OrdinaryMultiplicityMatrixR6.matching (entry H N rho psi)
    (entry_invariant H N rho psi) hcard htotal

theorem entry_eq_indicator (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    entry H N rho psi chi beta =
      if matching H N rho psi cover hcard htotal chi = beta then 1 else 0 := by
  letI : MulAction.IsPretransitive H (Packet N rho) :=
    OrdinaryCyclicPacketActionR6.pretransitive N rho H.subtype cover
  letI : MulAction.IsPretransitive H (Packet (N.subgroupOf H) psi) :=
    OrdinaryCyclicPacketActionR6.pretransitive (N.subgroupOf H) psi (MonoidHom.id H)
      (fun h => ⟨1, h, by simp⟩)
  have hg := OrdinaryMultiplicityMatrixR6.entry_eq_indicator (entry H N rho psi)
    (entry_invariant H N rho psi) hcard htotal chi beta
  by_cases he : matching H N rho psi cover hcard htotal chi = beta
  · have he' : OrdinaryMultiplicityMatrixR6.matching (entry H N rho psi)
        (entry_invariant H N rho psi) hcard htotal chi = beta := by
      simpa only [matching] using he
    rw [if_pos he]
    simpa only [if_pos he'] using hg
  · have he' : OrdinaryMultiplicityMatrixR6.matching (entry H N rho psi)
        (entry_invariant H N rho psi) hcard htotal chi ≠ beta := by
      simpa only [matching] using he
    rw [if_neg he]
    simpa only [if_neg he'] using hg

theorem pairing_eq_indicator (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta.val (intersectionEquiv H N p))) =
      if matching H N rho psi cover hcard htotal chi = beta then 1 else 0 := by
  rw [← entry_cast, entry_eq_indicator H N rho psi cover hcard htotal]
  split_ifs <;> simp

end Feit.OrdinaryNoncyclicPacketMatchingR13
