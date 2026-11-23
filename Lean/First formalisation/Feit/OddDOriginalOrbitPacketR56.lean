import Feit.OddDOriginalEnrichedActionR55
import Feit.OddDOriginalLiteralIncidenceR55

/-! The actual enriched N-orbit-to-packet map in odd_d_equal_cusps.tex334-347.
Indices are the retained occurring irreducibles of the SAME rho|N projector.
Inner class invariance makes their unique projected packet assignment constant
on the SAME N-orbits. Clifford conjugacy then proves the descended map onto.
This intermediate attachment consumes the already-derived literal weight-one
rule; the original Clifford/Taylor producer remains its upstream application.
No hcard, arbitrary finite E, quotient identification, regular-embedding
formula or desired equivalence is supplied or concluded here. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalOrbitPacketR56
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55

variable {G Pair : Type} [Group G] [Finite G] [Finite Pair]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))

local instance : Fintype (Index N rho U B theta j) := Fintype.ofFinite _

variable [Nonempty (Index N rho U B theta j)]
  (hweight : ∀ x : Index N rho U B theta j,
    characterInnerProduct (x.2.val : B x.1 → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype)
          (U x.1) (theta x.1)).comp (j x.1))) = 1)

/-- The relation uses the actual enriched character and its literal projector. -/
abbrev indexIncidence (x : Index N rho U B theta j) (p : Packet N rho) : Prop :=
  incidence N rho (fun y : Index N rho U B theta j => B y.1)
    (fun y => U y.1) (fun y => theta y.1) (fun y => j y.1) (fun y => y.2.val) x p

include eU eB hU hJ htheta hB hweight in
private theorem index_unique (x : Index N rho U B theta j) :
    ∃! p : Packet N rho, indexIncidence N rho U B theta j x p := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  exact unique_packet N rho (fun y : Index N rho U B theta j => B y.1)
    (fun y => U y.1) (fun y => theta y.1) (fun y => j y.1) (fun y => y.2.val)
    hweight x

/-- Select the unique packet constituent already proved by projected weight one. -/
def assignedIndex (x : Index N rho U B theta j) : Packet N rho :=
  Classical.choose (index_unique N rho U B theta j eU eB hU hJ htheta hB hweight x)

theorem assignedIndex_mem (x : Index N rho U B theta j) :
    indexIncidence N rho U B theta j x (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x) :=
  (Classical.choose_spec (index_unique N rho U B theta j eU eB hU hJ htheta hB hweight x)).1

private theorem assignedIndex_eq (x : Index N rho U B theta j) (p : Packet N rho)
    (hp : indexIncidence N rho U B theta j x p) :
    assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x = p :=
  ((Classical.choose_spec (index_unique N rho U B theta j eU eB hU hJ htheta hB hweight x)).2 p hp).symm

include hU hJ htheta hB in
/-- Forward transport of the original projected incidence, on the literal Index. -/
theorem incidence_transport (g : G) (x : Index N rho U B theta j)
    (p q : Packet N rho)
    (hchi : ∀ n : N, q.down.val ((MulAut.conjNormal g) n) = p.down.val n)
    (hp : indexIncidence N rho U B theta j x p) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    indexIncidence N rho U B theta j (g • x) q := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  have he := OddDOriginalProjectedTransportR55.projected_pairing_transport
    (U x.1) (U (g • x.1)) (theta x.1) (theta (g • x.1))
    (MulAut.conjNormal g) (eU g x.1) (eB g x.1) (j x.1) (j (g • x.1))
    (hU g x.1) (hJ g x.1) (htheta g x.1) p.down.val q.down.val hchi
    x.2.val (g • x).2.val
    (OddDOriginalEnrichedActionR55.action_character N rho U B theta j eU eB hU hJ htheta hB g x)
  change characterInnerProduct ((g • x).2.val : B (g • x.1) → ℂ) _ ≠ 0
  exact fun hz => hp (he.symm.trans hz)

/-- An actual N-conjugate has the same packet assignment by class invariance. -/
theorem assignedIndex_inner (n : N) (x : Index N rho U B theta j) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight ((n : G) • x) = assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  apply assignedIndex_eq N rho U B theta j eU eB hU hJ htheta hB hweight
  apply incidence_transport N rho U B theta j eU eB hU hJ htheta hB (n : G) x
  · intro b
    have he : (MulAut.conjNormal (n : G)) b = n * b * n⁻¹ := by
      apply Subtype.ext
      rfl
    rw [he]
    exact (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x).down.val.apply_conj b n
  · exact assignedIndex_mem N rho U B theta j eU eB hU hJ htheta hB hweight x

/-- Descend through the very N-orbit relation counted by GlobalCount. -/
def quotientPacket :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    MulAction.orbitRel.Quotient N (Index N rho U B theta j) → Packet N rho := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  exact Quotient.lift (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight) (by
    intro x y hxy
    obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp hxy)
    have hi := assignedIndex_inner N rho U B theta j eU eB hU hJ htheta hB hweight n y
    change assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight (n • y) = assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight y at hi
    rw [hn] at hi
    exact hi)

theorem quotientPacket_mk (x : Index N rho U B theta j) :
    quotientPacket N rho U B theta j eU eB hU hJ htheta hB hweight (Quotient.mk _ x) = assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x := rfl

/-- The descended map still has exactly the representative's projected incidence. -/
theorem quotientPacket_incidence (x : Index N rho U B theta j) :
    indexIncidence N rho U B theta j x
      (quotientPacket N rho U B theta j eU eB hU hJ htheta hB hweight (Quotient.mk _ x)) :=
  assignedIndex_mem N rho U B theta j eU eB hU hJ htheta hB hweight x

/-- Actual Clifford conjugacy gives onto without any cardinality assumption. -/
theorem quotientPacket_surjective : Function.Surjective (quotientPacket N rho U B theta j eU eB hU hJ htheta hB hweight) := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  let x0 : Index N rho U B theta j := Classical.choice inferInstance
  intro p
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho
    (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x0).down.val p.down.val
    (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x0).down.property p.down.property
  refine ⟨Quotient.mk _ (g • x0), ?_⟩
  change assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight (g • x0) = p
  apply assignedIndex_eq N rho U B theta j eU eB hU hJ htheta hB hweight
  apply incidence_transport N rho U B theta j eU eB hU hJ htheta hB g x0
    (assignedIndex N rho U B theta j eU eB hU hJ htheta hB hweight x0) p
  · intro n
    have hv := congrArg (fun chi : Irr N => chi ((MulAut.conjNormal g) n)) hg
    simpa only [Irr.automorphism_apply, MulEquiv.symm_apply_apply] using hv.symm
  · exact assignedIndex_mem N rho U B theta j eU eB hU hJ htheta hB hweight x0

end Feit.OddDOriginalOrbitPacketR56
