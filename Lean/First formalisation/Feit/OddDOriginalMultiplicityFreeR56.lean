import Feit.OddDOriginalWeightedOrbitPacketR56

/-! Multiplicity one in the SAME original rho restricted to N.
Every actual packet constituent is reached by the constructed enriched
N-orbit map. The representative's literal U/theta projected weight is one;
the retained projected expansion therefore forces its ordinary restriction
coefficient to be one as well. No multiplicity-free premise, packet count,
cyclic quotient, regular-embedding certificate or replacement W/R is supplied.
Original geometry, base orbit, scalar/index and Taylor data stay INTERNAL.
Actual component/dual selftwist identification and packet cardinality remain
separate; this theorem does not manufacture GM applicability. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalMultiplicityFreeR56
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
/-- Every occurring ordinary constituent has coefficient one, derived from
its actual enriched representative and the SAME projected weight. -/
theorem original_pairing_eq_one (chi : Irr N)
    (hchi : Irr.LiesAbove N.subtype chi rho) :
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  obtain ⟨hne, hw⟩ := OddDOriginalWeightedOrbitPacketR56.original_index_weights
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  letI : Nonempty (Index N rho U B theta j) := hne
  let p : Packet N rho := OrdinaryCharacterAction.selectedElement _ chi hchi
  obtain ⟨q, hq⟩ := OddDOriginalOrbitPacketR56.quotientPacket_surjective
    N rho U B theta j eU eB hU hJ htheta hB hw p
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  have hi := OddDOriginalOrbitPacketR56.quotientPacket_incidence
    N rho U B theta j eU eB hU hJ htheta hB hw x
  rw [hq] at hi
  change characterInnerProduct (x.2.val : B x.1 → ℂ)
    (Representation.character
      ((representation chi.realization.representation (U x.1) (theta x.1)).comp
        (j x.1))) ≠ 0 at hi
  obtain ⟨psi, hp, hm, hu⟩ := OddDOriginalProjectedPacketR55.exists_unique_projected_packet
    N.subtype rho (U x.1) (theta x.1) (j x.1) x.2.val (hw x)
  have he : chi = psi := hu chi hchi hi
  rw [he]
  exact hp

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- The actual restriction is multiplicity free; no cyclicity assumption
or supplied ordinary multiplicity bound is used. -/
theorem original_pairing_zero_or_one (chi : Irr N) :
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 0 ∨
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 := by
  classical
  by_cases hz : characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 0
  · exact Or.inl hz
  · exact Or.inr (original_pairing_eq_one
      N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit chi hz)

end Feit.OddDOriginalMultiplicityFreeR56
