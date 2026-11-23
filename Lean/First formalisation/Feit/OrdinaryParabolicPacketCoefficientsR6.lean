import Feit.OrdinaryCyclicPacketCoefficientsR6
import Feit.OrdinaryParabolicPacketMatchingR6

/-! The actual parabolic induction coefficient is precisely the indicator
of the constructed Levi-packet matching, including its zero entries. The
source all-twist and selftwist-count hypotheses remain explicit. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryParabolicPacketCoefficientsR6
open OrdinarySurjectiveInflationR6 OrdinaryInflationPacketsR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6
open OrdinaryParabolicPacketMatchingR6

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

theorem pairing_eq_indicator (chi : Packet N rho) (beta : Packet D psi) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (fun u => beta.val (fC (intersectionEquiv P N u)))) =
      if matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi = beta
        then 1 else 0 := by
  let e := packetEquiv f hf (N.subgroupOf P) D fC hfC hsquare psi
  have he : parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi = e beta ↔
      matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi = beta := by
    constructor
    · intro hh
      change e.symm (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi) = beta
      rw [hh, e.symm_apply_apply]
    · intro hh
      have hh' := congrArg e hh
      change e (e.symm (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi)) = e beta at hh'
      simpa only [e.apply_symm_apply] using hh'
  have hp := OrdinaryCyclicPacketCoefficientsR6.pairing_eq_indicator P N rho (inflate f hf psi)
    cover (parabolic_selftwist_card P N D f hf fC hfC hsquare rho psi hself)
    (parabolic_twist_pairing P N f hf rho psi htwist) chi (e beta)
  change characterInnerProduct (chi.val : N → ℂ)
    (inducedCharacterFunction (P.subgroupOf N) (fun u =>
      (inflate fC hfC beta.val) (intersectionEquiv P N u))) =
      if parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi = e beta
        then 1 else 0 at hp
  simpa only [inflate_apply, he] using hp

theorem pairing_ne_zero_iff (chi : Packet N rho) (beta : Packet D psi) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N)
        (fun u => beta.val (fC (intersectionEquiv P N u)))) ≠ 0 ↔
      matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi = beta := by
  rw [pairing_eq_indicator P N D f hf fC hfC hsquare rho psi cover hself htwist]
  split_ifs <;> simp_all

end Feit.OrdinaryParabolicPacketCoefficientsR6
