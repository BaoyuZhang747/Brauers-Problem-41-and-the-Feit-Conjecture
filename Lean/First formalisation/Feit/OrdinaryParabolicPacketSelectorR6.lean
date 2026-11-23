import Feit.OrdinaryIntersectionPacketCovarianceR6
import Feit.OrdinaryParabolicPacketCoefficientsR6
import Feit.FiniteInductionPairingR3

/-! The actual constructed parabolic matching selects one literal inflated
Levi constituent in the exact intersection packet. Multiplicity one and
uniqueness follow from the proved induction indicator and Frobenius reciprocity.
Only the original all-twist and selftwist-count obligations remain upstream. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryParabolicPacketSelectorR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryParabolicPacketMatchingR6 OrdinaryIntersectionPacketCovarianceR6

variable {G L : Type} [Group G] [Fintype G] [Group L] [Finite L]
  (P N : Subgroup G) [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (P ⧸ N.subgroupOf P)]
  (D : Subgroup L) [D.Normal] [IsCyclic (L ⧸ D)]
  (f : P →* L) (hf : Function.Surjective f)
  (fC : N.subgroupOf P →* D) (hfC : Function.Surjective fC)
  (hsquare : ∀ c : N.subgroupOf P, (fC c : L) = f c.val)
  (rho : Irr G) (psi : Irr L) [Fintype (G ⧸ N →* ℂˣ)]
  (cover : ∀ g : G, ∃ n : N, ∃ p : P, g = (n : G) * (p : G))
  (hself : Nat.card {ell : G ⧸ N →* ℂˣ //
    rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : L ⧸ D →* ℂˣ // psi.twist (ell.comp (QuotientGroup.mk' D)) = psi})
  (htwist : ∀ ell : G ⧸ N →* ℂˣ,
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction P (fun p => psi (f p))) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0)

theorem restriction_pairing_indicator (chi : Packet N rho) (beta : Packet D psi) :
    characterInnerProduct (inflatedCharacter P N D fC hfC beta.val : P.subgroupOf N → ℂ)
      (fun u => chi.val u.val) =
      if matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi = beta
        then 1 else 0 := by
  rw [← FiniteInductionPairingR3.induced_irr_irr]
  rw [characterInnerProduct_comm]
  have hv : (inflatedCharacter P N D fC hfC beta.val : P.subgroupOf N → ℂ) =
      (fun u => beta.val (fC (intersectionEquiv P N u))) := by
    funext u
    exact (VirtualFiberProduct.pullbackIrr_apply _ _ u).trans
      (OrdinarySurjectiveInflationR6.inflate_apply _ _ _ _)
  rw [hv]
  exact OrdinaryParabolicPacketCoefficientsR6.pairing_eq_indicator
    P N D f hf fC hfC hsquare rho psi cover hself htwist chi beta

def selected (chi : Packet N rho) : Irr (P.subgroupOf N) :=
  inflatedCharacter P N D fC hfC
    (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val

theorem selected_mem (chi : Packet N rho) :
    selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi ∈
      packetSet P N D fC hfC psi :=
  inflatedCharacter_mem P N D fC hfC psi _

theorem selected_pairing_one (chi : Packet N rho) :
    characterInnerProduct
      (selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi : P.subgroupOf N → ℂ)
      (fun u => chi.val u.val) = 1 := by
  unfold selected
  rw [restriction_pairing_indicator P N D f hf fC hfC hsquare rho psi cover hself htwist]
  simp

theorem unique_in_packet (chi : Packet N rho) (eta : Irr (P.subgroupOf N))
    (heta : eta ∈ packetSet P N D fC hfC psi)
    (hpairing : characterInnerProduct (eta : P.subgroupOf N → ℂ) (fun u => chi.val u.val) = 1) :
    eta = selected P N D f hf fC hfC hsquare rho psi cover hself htwist chi := by
  obtain ⟨beta, rfl⟩ := heta
  rw [restriction_pairing_indicator P N D f hf fC hfC hsquare rho psi cover hself htwist] at hpairing
  have hb : matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi = beta := by
    by_contra hn
    simp only [hn, ite_false] at hpairing
    exact zero_ne_one hpairing
  simp only [selected, hb]

end Feit.OrdinaryParabolicPacketSelectorR6
