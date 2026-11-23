import Feit.OrdinaryIndexedPacketMatchingR13
import Feit.OrdinaryParabolicPacketTotalR13

/-! The literal abelian all-twist identity constructs the matching of original
indexed upper and Levi constituents. Both induction terms use the parabolic
and the same surjective inflation maps. No natural total or matching is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryParabolicIndexedMatchingR13
open OrdinarySurjectiveInflationR6 OrdinaryInductionPacketTotalR6

variable {G L I J : Type} [Group G] [Fintype G] [Group L] [Finite L]
  [Fintype I] [Fintype J]
  (P N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)]
  [Fintype (Irr (G ⧸ N))] [Fintype (G ⧸ N →* ℂˣ)]
  (D : Subgroup L) (f : P →* L) (hf : Function.Surjective f)
  (fC : N.subgroupOf P →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : N.subgroupOf P, (fC c : L) = f (c : P))
  (rho : Irr G) (psi : Irr L) (chi : I → Irr N) (beta : J → Irr D)
  (hchi : Function.Injective chi) (hbeta : Function.Injective beta)
  (hrho : ∀ n : N, rho n.val = ∑ i, chi i n)
  (hpsi : ∀ d : D, psi d.val = ∑ j, beta j d)
  (hcard : Fintype.card I = Fintype.card J)
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g = (n : G) * (p : G))
  (htotal : (∑ tau : Irr (G ⧸ N), characterInnerProduct
    (fun g => tau (QuotientGroup.mk' N g) * rho g)
    (inducedCharacterFunction P (fun p => psi (f p)))) = (Fintype.card I : ℂ))

def matching : I ≃ J :=
  OrdinaryIndexedPacketMatchingR13.matching P N rho (inflate f hf psi)
    chi (fun j => inflate fC hfC (beta j)) hchi
    ((inflate_injective fC hfC).comp hbeta) hrho
    (OrdinaryParabolicPacketTotalR13.inflated_restriction_expansion
      P N D f hf fC hfC hsquare psi beta hpsi) hcard
    (OrdinaryParabolicPacketTotalR13.total_eq_card P N D f hf fC hfC hsquare
      cover rho psi chi beta hrho hpsi htotal) cover

theorem pairing_eq_indicator (i : I) (j : J) :
    characterInnerProduct (chi i : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (fun p => beta j (fC (intersectionEquiv P N p)))) =
      if matching P N D f hf fC hfC hsquare rho psi chi beta hchi hbeta
          hrho hpsi hcard cover htotal i = j then 1 else 0 := by
  have h := OrdinaryIndexedPacketMatchingR13.pairing_eq_indicator P N rho (inflate f hf psi)
    chi (fun j => inflate fC hfC (beta j)) hchi
    ((inflate_injective fC hfC).comp hbeta) hrho
    (OrdinaryParabolicPacketTotalR13.inflated_restriction_expansion
      P N D f hf fC hfC hsquare psi beta hpsi) hcard
    (OrdinaryParabolicPacketTotalR13.total_eq_card P N D f hf fC hfC hsquare
      cover rho psi chi beta hrho hpsi htotal) cover i j
  by_cases he : matching P N D f hf fC hfC hsquare rho psi chi beta hchi hbeta
      hrho hpsi hcard cover htotal i = j
  · have he' : OrdinaryIndexedPacketMatchingR13.matching P N rho (inflate f hf psi)
          chi (fun j => inflate fC hfC (beta j)) hchi
          ((inflate_injective fC hfC).comp hbeta) hrho
          (OrdinaryParabolicPacketTotalR13.inflated_restriction_expansion
            P N D f hf fC hfC hsquare psi beta hpsi) hcard
          (OrdinaryParabolicPacketTotalR13.total_eq_card P N D f hf fC hfC hsquare
            cover rho psi chi beta hrho hpsi htotal) cover i = j := by
      simpa only [matching] using he
    rw [if_pos he]
    simpa only [inflate_apply, if_pos he'] using h
  · have he' : OrdinaryIndexedPacketMatchingR13.matching P N rho (inflate f hf psi)
          chi (fun j => inflate fC hfC (beta j)) hchi
          ((inflate_injective fC hfC).comp hbeta) hrho
          (OrdinaryParabolicPacketTotalR13.inflated_restriction_expansion
            P N D f hf fC hfC hsquare psi beta hpsi) hcard
          (OrdinaryParabolicPacketTotalR13.total_eq_card P N D f hf fC hfC hsquare
            cover rho psi chi beta hrho hpsi htotal) cover i ≠ j := by
      simpa only [matching] using he
    rw [if_neg he]
    simpa only [inflate_apply, if_neg he'] using h

theorem pairing_ne_zero_iff (i : I) (j : J) :
    characterInnerProduct (chi i : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (fun p => beta j (fC (intersectionEquiv P N p)))) ≠ 0 ↔
      matching P N D f hf fC hfC hsquare rho psi chi beta hchi hbeta
        hrho hpsi hcard cover htotal i = j := by
  rw [pairing_eq_indicator P N D f hf fC hfC hsquare rho psi chi beta hchi hbeta
    hrho hpsi hcard cover htotal]
  split_ifs <;> simp_all

end Feit.OrdinaryParabolicIndexedMatchingR13
