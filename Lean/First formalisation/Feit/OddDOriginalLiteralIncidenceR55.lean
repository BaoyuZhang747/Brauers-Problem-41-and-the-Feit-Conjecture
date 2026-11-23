import Feit.OddDOriginalProjectedPacketR55
import Feit.OddDOriginalProjectedTransportR55
import Feit.OddDOriginalPacketIncidenceR54
import Feit.OrdinaryCliffordOrbitR3

/-! The literal incidence in odd_d_equal_cusps.tex334-342. The packet is
the actual ordinary constituents of rho restricted to N. Its action and
transitivity reuse ordinary Clifford theory. Projected weight one derives
unique assignment, and actual subgroup/character transports derive incidence
equivariance. The retained finite incidence argument then gives a bijection.
Actual enriched N-orbit representatives, projector identification, geometric
transport maps and the equality of their cardinality with the packet remain
INTERNAL original applications. No incidence uniqueness, covariance or packet
transitivity is assumed; no new action or representation framework is built. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalLiteralIncidenceR55
open IsotypicStabilizerTraceR2 OrdinaryCharacterAction

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (rho : Irr G)

/-- The literal finite restriction packet, with the existing selected carrier. -/
abbrev Packet := Selected {chi : Irr N | Irr.LiesAbove N.subtype chi rho}

private theorem packet_stable :
    IsStable (MulAut.conjNormal : G →* MulAut N)
      {chi : Irr N | Irr.LiesAbove N.subtype chi rho} := by
  intro g chi hchi
  change characterInnerProduct (Irr.automorphism (MulAut.conjNormal g) chi : N → ℂ)
    ((rho : G → ℂ) ∘ N.subtype) ≠ 0
  rwa [OrdinaryCliffordOrbitR3.pairing_conjugate]

local instance : MulAction G (Packet N rho) :=
  selectedAction (MulAut.conjNormal : G →* MulAut N) _ (packet_stable N rho)

private theorem packet_transitive (p q : Packet N rho) : ∃ g : G, g • p = q := by
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho
    p.down.val q.down.val p.down.property q.down.property
  refine ⟨g, ?_⟩
  apply selectedCharacter_injective
  exact hg

variable {E : Type} [Fintype E] [Nonempty E] [MulAction G E]
  (B : E → Type) [∀ e, Group (B e)] [∀ e, Finite (B e)]
  (U : E → Subgroup N) (theta : ∀ e, Irr (U e))
  (j : ∀ e, B e →* stabilizer (U e) (theta e)) (eta : ∀ e, Irr (B e))

/-- Incidence is the nonzero pairing on the SAME literal projected space. -/
def incidence (e : E) (p : Packet N rho) : Prop :=
  characterInnerProduct (eta e : B e → ℂ)
    (Representation.character
      ((representation p.down.val.realization.representation (U e) (theta e)).comp (j e))) ≠ 0

variable (htotal : ∀ e : E, characterInnerProduct (eta e : B e → ℂ)
  (Representation.character
    ((representation (rho.realization.representation.comp N.subtype) (U e) (theta e)).comp
      (j e))) = 1)

include htotal in
/-- The actual projected weight-one result supplies the old hone obligation. -/
theorem unique_packet (e : E) : ∃! p : Packet N rho, incidence N rho B U theta j eta e p := by
  obtain ⟨chi, hc, hm, hu⟩ :=
    OddDOriginalProjectedPacketR55.exists_unique_projected_packet
      N.subtype rho (U e) (theta e) (j e) (eta e) (htotal e)
  have hcne : Irr.LiesAbove N.subtype chi rho := by
    change characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [hc]
    exact one_ne_zero
  let p : Packet N rho := selectedElement _ chi hcne
  refine ⟨p, ?_, ?_⟩
  · change characterInnerProduct (eta e : B e → ℂ)
      (Representation.character
        ((representation chi.realization.representation (U e) (theta e)).comp (j e))) ≠ 0
    rw [hm]
    exact one_ne_zero
  · intro q hq
    apply selectedCharacter_injective
    exact hu q.down.val q.down.property hq

variable
  (eU : ∀ (g : G) (e : E), U e ≃* U (g • e))
  (eB : ∀ (g : G) (e : E), B e ≃* B (g • e))
  (hU : ∀ g e (u : U e), (eU g e u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g e (b : B e), inclusion (U (g • e)) (theta (g • e)) (j (g • e) (eB g e b)) =
    (MulAut.conjNormal g) (inclusion (U e) (theta e) (j e b)))
  (htheta : ∀ g e (u : U e), theta (g • e) (eU g e u) = theta e u)
  (heta : ∀ g e (b : B e), eta (g • e) (eB g e b) = eta e b)

include hU hJ htheta heta in
/-- Reindexed projector and pairing covariance supplies the old hequiv
obligation. Inverse pullback is the existing left character action. -/
theorem incidence_equivariant (g : G) (e : E) (p : Packet N rho)
    (hp : incidence N rho B U theta j eta e p) :
    incidence N rho B U theta j eta (g • e) (g • p) := by
  have hchi (n : N) : (g • p).down.val ((MulAut.conjNormal g) n) = p.down.val n := by
    change Irr.automorphism (MulAut.conjNormal g) p.down.val ((MulAut.conjNormal g) n) = _
    rw [Irr.automorphism_apply, MulEquiv.symm_apply_apply]
  have he := OddDOriginalProjectedTransportR55.projected_pairing_transport
    (U e) (U (g • e)) (theta e) (theta (g • e)) (MulAut.conjNormal g)
    (eU g e) (eB g e) (j e) (j (g • e)) (hU g e) (hJ g e) (htheta g e)
    p.down.val (g • p).down.val hchi (eta e) (eta (g • e)) (heta g e)
  change characterInnerProduct (eta (g • e) : B (g • e) → ℂ) _ ≠ 0
  rw [he]
  exact hp

include htotal hU hJ htheta heta in
/-- The original finite association is now a bijection, with all three
formerly abstract uniqueness/equivariance/transitivity clauses derived.
The actual enriched-orbit/cardinality identification is still explicit. -/
theorem original_incidence_bijection
    (hcard : Fintype.card E = Fintype.card (Packet N rho)) :
    ∃ f : E ≃ Packet N rho, ∀ e, incidence N rho B U theta j eta e (f e) := by
  let rel := incidence N rho B U theta j eta
  have hone : ∀ e, ∃! p, rel e p := unique_packet N rho B U theta j eta htotal
  have hequiv : ∀ g e p, rel e p → rel (g • e) (g • p) :=
    incidence_equivariant N rho B U theta j eta eU eB hU hJ htheta heta
  have hb := OddDOriginalPacketIncidenceR54.assigned_bijective rel hone hequiv
    (packet_transitive N rho) hcard
  refine ⟨Equiv.ofBijective (OddDOriginalPacketIncidenceR54.assigned rel hone) hb, ?_⟩
  intro e
  exact OddDOriginalPacketIncidenceR54.assigned_mem rel hone e

end Feit.OddDOriginalLiteralIncidenceR55
