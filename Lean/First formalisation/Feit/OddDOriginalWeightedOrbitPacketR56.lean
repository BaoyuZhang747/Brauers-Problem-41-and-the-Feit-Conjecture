import Feit.OddDOriginalOrbitPacketR56
import Feit.OddDOriginalLiteralGlobalOrbitR55

/-! Original same-projector weights and the actual orbit-to-packet map.
The literal rational-centralizer action and its derived two-character fibre
give weight one at the original U/theta projector. Actual subgroup coordinates
and the already constructed global enriched orbit spread this weight to every
literal Index. Thus both nonemptiness and weight one are derived before using
the retained same-N-quotient packet map. No arbitrary W/R, supplied weight,
enriched transitivity, packet cardinality or quotient equivalence is present.
Original base geometry, centralizer image, Clifford/scalar/index and Taylor
data remain INTERNAL. The noncyclic regular-embedding/GM application and
injectivity remain separate; surjectivity does not imply either. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalWeightedOrbitPacketR56
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55

variable {G Pair C Z0 : Type} [Group G] [Finite G] [Finite Pair] [Group C] [Group Z0] {s : ℕ}
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))
  (p0 : Pair) (F : C →* C)
  (phi : F.eqLocus (MonoidHom.id C) →* G) (hphi : Function.Injective phi)
  (a : F.eqLocus (MonoidHom.id C) →* MulAut (U p0))
  (hlabel : ∀ h u, theta p0 (a h u) = theta p0 u)
  (hconj : ∀ h (u : U p0),
    phi h * ((u : N) : G) * (phi h)⁻¹ = (((a h u : U p0) : N) : G))
  [Nontrivial (space (rho.realization.representation.comp N.subtype) (U p0) (theta p0))]

variable (Z : Subgroup C) (hZ : Z ≤ Subgroup.center C)
  (z0 : C) (hz0 : z0 ∈ Z) (hz02 : z0 * z0 = 1)
  (volume : (Fin (2 * s) → ZMod 2) → C)
  (delta : Fin (2 * s) → ZMod 2)
  (hdeltaEven : (∑ i, delta i) = 0)
  (hdelta : ¬ ∀ i j, delta i = delta j)
  (hF : ∀ v, (∑ i, v i) = 0 →
    F (volume v) = z0 ^ (OddDOriginalRationalSwapR54.dot delta v).val * volume v)
  (hcommVolume : ∀ v w, (∑ i, v i) = 0 → (∑ i, w i) = 0 →
    ⁅volume v, volume w⁆ = z0 ^ (OddDOriginalRationalSwapR54.dot v w).val)
  (hLang : ∀ a ∈ Z, ∃ z ∈ Z, z⁻¹ * F z = a)
  (B0 : Subgroup (F.eqLocus (MonoidHom.id C))) [B0.Normal] [Finite B0]
  (z : Z0 →* Subgroup.center B0) (lambda : Z0 →* ℂˣ)
  (hscalar : ∀ c : Z0, ((OddDOriginalLiteralMultiplicityR55.originalAction N rho (U p0) (theta p0) phi a hlabel hconj).comp B0.subtype) (z c : B0) =
    (lambda c : ℂ) • (1 : Module.End ℂ (space (rho.realization.representation.comp N.subtype) (U p0) (theta p0))))
  (hcomm : ∀ u v : B0, ⁅u, v⁆ ∈ Subgroup.center B0)
  (hpair : ∀ u : B0, u ∉ Subgroup.center B0 →
    ∃ v : B0, ∃ c : Z0, (z c : B0) = ⁅u, v⁆ ∧ lambda c ≠ 1)
  (d : ℕ) (hindex : (Subgroup.center B0).index = d ^ 2)
  (c0 : Z0) (hnegative : (lambda c0 : ℂ) = -1)
  (h : Subgroup.center B0)
  (hbase : (((z c0 : B0) : (F.eqLocus (MonoidHom.id C))) : C) = z0)
  (hvolume : (((h : B0) : (F.eqLocus (MonoidHom.id C))) : C) = volume delta)


variable
  (htotal : Module.finrank ℂ (space
    (rho.realization.representation.comp N.subtype) (U p0) (theta p0)) = 2 * d)
  (himage : B0.map phi = (B p0).map N.subtype)
  (hJbase : ∀ b : B p0, inclusion (U p0) (theta p0) (j p0 b) = (b : N))
  [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))
  (hfix : ∀ h : F.eqLocus (MonoidHom.id C), phi h • p0 = p0)
  (hbaseOrbit : ∀ p : Pair, ∃ g : G, g • p0 = p)

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- Derive the literal total weight rule and an actual index from the same
original Clifford/Taylor fibre and geometric base-pair orbit. -/
theorem original_index_weights :
    Nonempty (Index N rho U B theta j) ∧
      ∀ x : Index N rho U B theta j,
        characterInnerProduct (x.2.val : B x.1 → ℂ)
          (Representation.character
            ((representation (rho.realization.representation.comp N.subtype)
              (U x.1) (theta x.1)).comp (j x.1))) = 1 := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  obtain ⟨x0, hp0, hglobal⟩ := OddDOriginalLiteralGlobalOrbitR55.original_index_orbit
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  obtain ⟨r, chi, psi, hne, hchi, hpsi, hcensus, hweight, hshift, hfiber⟩ :=
    OddDOriginalOccurringFiberR55.exists_original_occurring_fiber
      F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B0 (OddDOriginalLiteralMultiplicityR55.originalAction
        N rho (U p0) (theta p0) phi a hlabel hconj)
      z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
  have hw0 : characterInnerProduct (x0.2.val : B x0.1 → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype)
          (U x0.1) (theta x0.1)).comp (j x0.1))) = 1 := by
    rcases x0 with ⟨p, eta⟩
    change p = p0 at hp0
    subst p
    have he := OddDOriginalRationalCoordinatesR55.occurrence_pairing
      N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase eta.val
    exact he.symm.trans (hweight _ (he.trans_ne eta.property))
  refine ⟨⟨x0⟩, ?_⟩
  intro x
  obtain ⟨g, rfl⟩ := hglobal x
  exact (OddDOriginalTotalWeightsR55.total_pairing_transport
    N rho (U x0.1) (U (g • x0.1)) (theta x0.1) (theta (g • x0.1))
    g (eU g x0.1) (eB g x0.1) (j x0.1) (j (g • x0.1))
    (hU g x0.1) (hJ g x0.1) (htheta g x0.1) x0.2.val (g • x0).2.val
    (OddDOriginalEnrichedActionR55.action_character
      N rho U B theta j eU eB hU hJ htheta hB g x0)).trans hw0

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- Construct a surjection from the SAME N-orbit quotient to the actual
restriction packet, retaining every representative's projected incidence.
Neither a weight rule nor an arbitrary nonempty enriched set is supplied. -/
theorem original_quotient_packet :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∃ f : MulAction.orbitRel.Quotient N (Index N rho U B theta j) → Packet N rho,
      Function.Surjective f ∧ ∀ x : Index N rho U B theta j,
        OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x
          (f (Quotient.mk _ x)) := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  obtain ⟨hne, hw⟩ := original_index_weights
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  letI : Nonempty (Index N rho U B theta j) := hne
  refine ⟨OddDOriginalOrbitPacketR56.quotientPacket
    N rho U B theta j eU eB hU hJ htheta hB hw,
    OddDOriginalOrbitPacketR56.quotientPacket_surjective
      N rho U B theta j eU eB hU hJ htheta hB hw, ?_⟩
  intro x
  exact OddDOriginalOrbitPacketR56.quotientPacket_incidence
    N rho U B theta j eU eB hU hJ htheta hB hw x

end Feit.OddDOriginalWeightedOrbitPacketR56
