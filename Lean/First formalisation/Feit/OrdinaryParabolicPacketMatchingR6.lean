import Feit.OrdinaryInflationReturnsR6
import Feit.OrdinaryCyclicMatchedFieldsR6

/-! Match the original normal packet to the Levi packet using ordinary
induction from the actual parabolic of the literal inflated Levi character.
The all-twist formula, selftwist count and coefficient-return reconstruction
remain explicit OPEN structural obligations. No induction from the Levi is
substituted, and no packet map or individual field equality is assumed. -/

noncomputable section
open scoped Classical
namespace Feit.OrdinaryParabolicPacketMatchingR6
open OrdinarySurjectiveInflationR6 OrdinaryInflationPacketsR6 OrdinaryInflationReturnsR6
open OrdinaryCyclicPacketSumR6 OrdinaryInductionPacketTotalR6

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

include hself fC hfC hsquare in
theorem parabolic_selftwist_card :
    Nat.card {ell : G ⧸ N →* ℂˣ //
      rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} =
    Nat.card {ell : P ⧸ N.subgroupOf P →* ℂˣ //
      (inflate f hf psi).twist (ell.comp (QuotientGroup.mk' (N.subgroupOf P))) =
        inflate f hf psi} :=
  hself.trans (selftwist_card f hf (N.subgroupOf P) D fC hfC hsquare psi).symm

include htwist in
theorem parabolic_twist_pairing (ell : G ⧸ N →* ℂˣ) :
    characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
      (inducedCharacterFunction P (inflate f hf psi : P → ℂ)) =
      if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0 := by
  rw [show (inflate f hf psi : P → ℂ) = (fun p => psi (f p)) from
    funext (inflate_apply f hf psi)]
  exact htwist ell

def parabolicMatch : Packet N rho ≃ Packet (N.subgroupOf P) (inflate f hf psi) :=
  OrdinaryCyclicPacketMatchingR6.matching P N rho (inflate f hf psi) cover
    (parabolic_selftwist_card P N D f hf fC hfC hsquare rho psi hself)
    (parabolic_twist_pairing P N f hf rho psi htwist)

def matching : Packet N rho ≃ Packet D psi :=
  (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist).trans
    (packetEquiv f hf (N.subgroupOf P) D fC hfC hsquare psi).symm

theorem matching_inflation (chi : Packet N rho) :
    inflate fC hfC (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val =
      (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val := by
  have he := congrArg Subtype.val
    ((packetEquiv f hf (N.subgroupOf P) D fC hfC hsquare psi).apply_symm_apply
      (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi))
  exact he

theorem matching_pairing_one (chi : Packet N rho) :
    characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (P.subgroupOf N) (fun u =>
        (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val
          (fC (intersectionEquiv P N u)))) = 1 := by
  have hfun : (fun u : P.subgroupOf N =>
      (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val
        (fC (intersectionEquiv P N u))) =
      (fun u => (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val
        (intersectionEquiv P N u)) := by
    funext u
    rw [← inflate_apply fC hfC, matching_inflation]
  rw [hfun]
  exact OrdinaryCyclicPacketMatchingR6.matching_pairing_one P N rho (inflate f hf psi) cover
    (parabolic_selftwist_card P N D f hf fC hfC hsquare rho psi hself)
    (parabolic_twist_pairing P N f hf rho psi htwist) chi

theorem matching_field_eq
    (hG : BrauerRealisationInput G) (hP : BrauerRealisationInput P)
    (hN : BrauerRealisationInput N) (hC : BrauerRealisationInput (N.subgroupOf P))
    (hL : BrauerRealisationInput L)
    (hreturns : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∃ ell : G ⧸ N →* ℂˣ, Irr.galoisConjugate hG sigma rho =
        rho.twist (ell.comp (QuotientGroup.mk' N))) ↔
      (∃ ell : L ⧸ D →* ℂˣ, Irr.galoisConjugate hL sigma psi =
        psi.twist (ell.comp (QuotientGroup.mk' D))))
    (chi : Packet N rho) :
    chi.val.field = (matching P N D f hf fC hfC hsquare rho psi cover hself htwist chi).val.field := by
  have hr sigma := (hreturns sigma).trans
    (quotient_return_iff f hf (N.subgroupOf P) D fC hfC hsquare hP hL sigma psi).symm
  have he := OrdinaryCyclicMatchedFieldsR6.matching_field_eq P N rho (inflate f hf psi) cover
    (parabolic_selftwist_card P N D f hf fC hfC hsquare rho psi hself)
    (parabolic_twist_pairing P N f hf rho psi htwist) hG hP hN hC hr chi
  exact he.trans (packetEquiv_symm_field f hf (N.subgroupOf P) D fC hfC hsquare psi
    (parabolicMatch P N D f hf fC hfC hsquare rho psi cover hself htwist chi)).symm

end Feit.OrdinaryParabolicPacketMatchingR6
