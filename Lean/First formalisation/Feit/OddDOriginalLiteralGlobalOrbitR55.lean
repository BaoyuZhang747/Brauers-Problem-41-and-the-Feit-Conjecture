import Feit.OddDOriginalRationalCoordinatesR55
import Feit.OddDOriginalEnrichedOrbitR55

/-! The global original enriched orbit on the literal occurring Index of
the SAME rho|N U/theta projector. The rational centralizer acts by the
constructed originalAction, and its subgroup image constructs the actual
coordinates and inverse-left transport. Retained original Lang/Clifford/
Taylor data then populate the fibre and derive global transitivity from
the geometric base-pair orbit. The second conclusion identifies the SAME
N-action quotient with the orbit quotient counted by the retained sign
argument. No unrelated W/R, supplied enriched transitivity, coordinates,
covariance or quotient equivalence is introduced. Actual base geometry,
centralizer image, scalar/index/Taylor and count geometry remain INTERNAL.
The possible C2 x C2 quotient is not replaced by a cyclic quotient. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalLiteralGlobalOrbitR55
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55

variable {G Pair C Z0 : Type} [Group G] [Finite G] [Group C] [Group Z0] {s : ℕ}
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
/-- Original fibre population and constructed coordinates give the global
orbit of the SAME literal occurring indices. -/
theorem original_index_orbit :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∃ x0 : Index N rho U B theta j, x0.1 = p0 ∧
      ∀ x : Index N rho U B theta j, ∃ g : G, g • x0 = x := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  exact OddDOriginalEnrichedOrbitR55.exists_original_enriched_orbit
    F Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 (OddDOriginalLiteralMultiplicityR55.originalAction
      N rho (U p0) (theta p0) phi a hlabel hconj)
    z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    (fun x : Index N rho U B theta j => x.1)
    (fun g x => OddDOriginalEnrichedActionR55.action_base
      N rho U B theta j eU eB hU hJ htheta hB g x)
    p0 hbaseOrbit
    (OddDOriginalRationalCoordinatesR55.coordinates
      N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase)
    phi hfix
    (fun g x b => OddDOriginalRationalCoordinatesR55.coordinates_transport
      N rho U B theta j p0 phi hphi B0 himage a hlabel hconj hJbase
      eU eB hU hJ htheta hB hfix g x b)

include hphi hlabel hconj hZ hz0 hz02 hdeltaEven hdelta hF hcommVolume hLang
  hscalar hcomm hpair hindex hnegative hbase hvolume htotal himage hJbase
  hU hJ htheta hB hfix hbaseOrbit in
/-- The whole literal Index quotient has exactly the cardinality of the
SAME N-action on any one of its G-orbits. Original orbit population is
derived here; no transitivity or quotient-identification premise is used. -/
theorem original_quotient_card (x : Index N rho U B theta j) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    Nat.card (MulAction.orbitRel.Quotient N (Index N rho U B theta j)) =
      Nat.card (MulAction.orbitRel.Quotient N (MulAction.orbit G x)) := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  obtain ⟨x0, hp0, hglobal⟩ := original_index_orbit
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  have hall : ∀ y : Index N rho U B theta j, ∃ g : G, g • x = y := by
    obtain ⟨gx, hgx⟩ := hglobal x
    intro y
    obtain ⟨gy, hgy⟩ := hglobal y
    refine ⟨gy * gx⁻¹, ?_⟩
    rw [mul_smul, ← hgx, inv_smul_smul, hgy]
  let e : (MulAction.orbit G x) ≃ Index N rho U B theta j :=
    { toFun := Subtype.val
      invFun := fun y => ⟨y, MulAction.mem_orbit_iff.mpr (hall y)⟩
      left_inv := fun y => Subtype.ext rfl
      right_inv := fun y => rfl }
  have hrel : ∀ v w : MulAction.orbit G x,
      MulAction.orbitRel N (MulAction.orbit G x) v w ↔
        MulAction.orbitRel N (Index N rho U B theta j) (e v) (e w) := by
    intro v w
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
      MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, congrArg Subtype.val hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, Subtype.ext hn⟩
  exact (Nat.card_congr (Quotient.congr e hrel)).symm

end Feit.OddDOriginalLiteralGlobalOrbitR55
