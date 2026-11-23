import Feit.OrdinaryQuotientTwistSumR6
import Feit.OrdinaryCyclicPacketSumR6
import Feit.OrdinaryMultiplicityMatrixR6
import Feit.MultiplicityOneMackeyR6

/-! The actual nonnegative induction matrix has total equal to the upper
cyclic packet size when the literal all-twist coefficients are zero/one.
The product-cover Mackey formula and both packet expansions are derived,
not hypotheses. Actual marked Harish--Chandra branching remains upstream. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.OrdinaryInductionPacketTotalR6
open OrdinaryCyclicPacketSumR6 OrdinaryMultiplicityMatrixR6

variable {G : Type} [Group G] [Fintype G] (H N : Subgroup G)

def intersectionEquiv : H.subgroupOf N ≃* N.subgroupOf H where
  toFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  invFun p := ⟨⟨p.val.val, p.property⟩, p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem induced_sum {I : Type*} [Fintype I] (P : Subgroup G)
    (f : I → P → ℂ) :
    inducedCharacterFunction P (fun p => ∑ i, f i p) =
      fun g => ∑ i, inducedCharacterFunction P (f i) g := by
  classical
  have hs (g x : G) : inductionSummand P (fun p => ∑ i, f i p) g x =
      ∑ i, inductionSummand P (f i) g x := by
    unfold inductionSummand
    by_cases hx : x⁻¹ * g * x ∈ P <;> simp [hx]
  funext g
  unfold inducedCharacterFunction
  simp_rw [hs]
  rw [Finset.sum_comm, Finset.mul_sum]

variable [N.Normal] [IsCyclic (G ⧸ N)]
  [IsCyclic (H ⧸ N.subgroupOf H)]
  (cover : ∀ g : G, ∃ n : N, ∃ h : H, g = (n : G) * (h : G))
  (rho : Irr G) (psi : Irr H)

include cover in
theorem restricted_induced_eq_sum :
    (inducedCharacterFunction H (psi : H → ℂ)) ∘ N.subtype =
      fun n => ∑ beta : Packet (N.subgroupOf H) psi,
        inducedCharacterFunction (H.subgroupOf N)
          (fun p => beta.val (intersectionEquiv H N p)) n := by
  classical
  let : Fintype N := Fintype.ofFinite N
  let : Fintype H := Fintype.ofFinite H
  funext n
  have hm := MultiplicityOneMackeyR6.restrict_induced H N cover psi.realization n
  rw [Irr.realization_character] at hm
  change inducedCharacterFunction H (psi : H → ℂ) (n : G) = _
  rw [hm]
  have hf : (fun p : H.subgroupOf N => psi ⟨p.val.val, p.property⟩) =
      fun p => ∑ beta : Packet (N.subgroupOf H) psi,
        beta.val (intersectionEquiv H N p) := by
    funext p
    exact restriction_value (N.subgroupOf H) psi (intersectionEquiv H N p)
  rw [hf, induced_sum]

def entry (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) : ℕ :=
  multiplicity (H.subgroupOf N) (intersectionEquiv H N).toMonoidHom chi.val beta.val

theorem entry_cast (chi : Packet N rho) (beta : Packet (N.subgroupOf H) psi) :
    (entry H N rho psi chi beta : ℂ) = characterInnerProduct (chi.val : N → ℂ)
      (inducedCharacterFunction (H.subgroupOf N)
        (fun p => beta.val (intersectionEquiv H N p))) :=
  multiplicity_cast (H.subgroupOf N) (intersectionEquiv H N).toMonoidHom chi.val beta.val

include cover in
theorem total_eq_packet_card [Fintype (G ⧸ N →* ℂˣ)]
    (htwist : ∀ ell : G ⧸ N →* ℂˣ,
      characterInnerProduct (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ)
        (inducedCharacterFunction H (psi : H → ℂ)) =
        if rho.twist (ell.comp (QuotientGroup.mk' N)) = rho then 1 else 0) :
    (∑ chi : Packet N rho, ∑ beta : Packet (N.subgroupOf H) psi,
      entry H N rho psi chi beta) = Fintype.card (Packet N rho) := by
  classical
  let : Fintype N := Fintype.ofFinite N
  have ht := OrdinaryQuotientTwistSumR6.restricted_pairing_eq_packet_card N rho
    (inducedCharacterFunction H (psi : H → ℂ)) htwist
  rw [restriction_eq_sum N rho, restricted_induced_eq_sum H N cover psi] at ht
  rw [inner_left_sum] at ht
  have hs (chi : Packet N rho) :
      characterInnerProduct (fun n : N => chi.val n)
        (fun n => ∑ beta : Packet (N.subgroupOf H) psi,
          inducedCharacterFunction (H.subgroupOf N)
            (fun p => beta.val (intersectionEquiv H N p)) n) =
        ∑ beta : Packet (N.subgroupOf H) psi, (entry H N rho psi chi beta : ℂ) := by
    rw [characterInnerProduct_comm, inner_left_sum]
    apply Finset.sum_congr rfl
    intro beta _
    rw [characterInnerProduct_comm]
    exact (entry_cast H N rho psi chi beta).symm
  simp_rw [hs] at ht
  rw [Nat.card_eq_fintype_card] at ht
  exact_mod_cast ht

end Feit.OrdinaryInductionPacketTotalR6
