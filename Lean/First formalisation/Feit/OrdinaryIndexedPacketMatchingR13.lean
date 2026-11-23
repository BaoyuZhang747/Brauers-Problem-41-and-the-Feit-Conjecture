import Feit.OrdinaryRestrictionPacketEnumerationR12
import Feit.OrdinaryNoncyclicPacketMatchingR13

/-! The actual distinct restriction summands inherit the derived packet matching.
The natural matrix total is an intermediate input, later supplied by the literal
abelian all-twist identity. Neither an indexing action nor a matching is supplied. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryIndexedPacketMatchingR13
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryRestrictionPacketEnumerationR12

variable {G I J : Type} [Group G] [Fintype G] [Fintype I] [Fintype J]
  (H N : Subgroup G) [N.Normal] (rho : Irr G) (psi : Irr H)
  (chi : I → Irr N) (beta : J → Irr (N.subgroupOf H))
  (hchi : Function.Injective chi) (hbeta : Function.Injective beta)
  (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
  (hpsi : ∀ c : N.subgroupOf H, psi c.val = ∑ j, beta j c)
  (hcard : Fintype.card I = Fintype.card J)
  (htotal : (∑ i, ∑ j, OrdinaryMultiplicityMatrixR6.multiplicity
    (H.subgroupOf N) (intersectionEquiv H N).toMonoidHom (chi i) (beta j)) =
      Fintype.card I)

include hchi hbeta hrho hpsi hcard in
theorem packet_card :
    Fintype.card (Packet N rho) = Fintype.card (Packet (N.subgroupOf H) psi) :=
  (Fintype.card_congr (enumeration N rho chi hchi hrho)).symm.trans
    (hcard.trans (Fintype.card_congr (enumeration (N.subgroupOf H) psi beta hbeta hpsi)))

include hchi hbeta hrho hpsi htotal in
theorem packet_total :
    (∑ c : Packet N rho, ∑ b : Packet (N.subgroupOf H) psi, entry H N rho psi c b) =
      Fintype.card (Packet N rho) := by
  let eI := enumeration N rho chi hchi hrho
  let eJ := enumeration (N.subgroupOf H) psi beta hbeta hpsi
  calc
    _ = ∑ i : I, ∑ b : Packet (N.subgroupOf H) psi, entry H N rho psi (eI i) b :=
      (Equiv.sum_comp eI _).symm
    _ = ∑ i : I, ∑ j : J, entry H N rho psi (eI i) (eJ j) :=
      Finset.sum_congr rfl (fun i _ => (Equiv.sum_comp eJ _).symm)
    _ = ∑ i, ∑ j, OrdinaryMultiplicityMatrixR6.multiplicity
        (H.subgroupOf N) (intersectionEquiv H N).toMonoidHom (chi i) (beta j) := rfl
    _ = Fintype.card I := htotal
    _ = Fintype.card (Packet N rho) := Fintype.card_congr eI

variable (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))

def matching : I ≃ J :=
  (enumeration N rho chi hchi hrho).trans
    ((OrdinaryNoncyclicPacketMatchingR13.matching H N rho psi cover
      (packet_card H N rho psi chi beta hchi hbeta hrho hpsi hcard)
      (packet_total H N rho psi chi beta hchi hbeta hrho hpsi htotal)).trans
        (enumeration (N.subgroupOf H) psi beta hbeta hpsi).symm)

theorem entry_eq_indicator (i : I) (j : J) :
    OrdinaryMultiplicityMatrixR6.multiplicity (H.subgroupOf N)
      (intersectionEquiv H N).toMonoidHom (chi i) (beta j) =
        if matching H N rho psi chi beta hchi hbeta hrho hpsi hcard htotal cover i = j
          then 1 else 0 := by
  let eI := enumeration N rho chi hchi hrho
  let eJ := enumeration (N.subgroupOf H) psi beta hbeta hpsi
  let e := OrdinaryNoncyclicPacketMatchingR13.matching H N rho psi cover
    (packet_card H N rho psi chi beta hchi hbeta hrho hpsi hcard)
    (packet_total H N rho psi chi beta hchi hbeta hrho hpsi htotal)
  have he : e (eI i) = eJ j ↔
      matching H N rho psi chi beta hchi hbeta hrho hpsi hcard htotal cover i = j := by
    constructor
    · intro h
      change eJ.symm (e (eI i)) = j
      exact (congrArg eJ.symm h).trans (eJ.symm_apply_apply j)
    · intro h
      change eJ.symm (e (eI i)) = j at h
      exact (eJ.apply_symm_apply (e (eI i))).symm.trans (congrArg eJ h)
  have hm := OrdinaryNoncyclicPacketMatchingR13.entry_eq_indicator H N rho psi cover
    (packet_card H N rho psi chi beta hchi hbeta hrho hpsi hcard)
    (packet_total H N rho psi chi beta hchi hbeta hrho hpsi htotal) (eI i) (eJ j)
  change OrdinaryMultiplicityMatrixR6.multiplicity (H.subgroupOf N)
    (intersectionEquiv H N).toMonoidHom (chi i) (beta j) =
      if e (eI i) = eJ j then 1 else 0 at hm
  simpa only [he] using hm

theorem pairing_eq_indicator (i : I) (j : J) :
    characterInnerProduct (chi i : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta j (intersectionEquiv H N p))) =
      if matching H N rho psi chi beta hchi hbeta hrho hpsi hcard htotal cover i = j
        then 1 else 0 := by
  calc
    _ = (OrdinaryMultiplicityMatrixR6.multiplicity (H.subgroupOf N)
        (intersectionEquiv H N).toMonoidHom (chi i) (beta j) : ℂ) :=
      (OrdinaryMultiplicityMatrixR6.multiplicity_cast (H.subgroupOf N)
        (intersectionEquiv H N).toMonoidHom (chi i) (beta j)).symm
    _ = _ := by
      rw [entry_eq_indicator H N rho psi chi beta hchi hbeta hrho hpsi hcard htotal cover]
      split_ifs <;> simp

end Feit.OrdinaryIndexedPacketMatchingR13
