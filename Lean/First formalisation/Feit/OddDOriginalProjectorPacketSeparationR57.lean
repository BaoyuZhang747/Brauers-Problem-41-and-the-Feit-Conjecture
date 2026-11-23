import Feit.OddDOriginalWeightedOrbitPacketR56
import Feit.OddDOriginalContributingOrbitR57
import Feit.OddDOriginalProjectorSeparationR54

/-! Finite-subgroup separation of the SAME original projector.
The original Clifford/Taylor fibre and geometric base orbit derive total
weight one. A nonzero chi-projector supplies an actual enriched index.
Equal values on its literal finite B subgroup then give the same incidence,
whose unique packet assignment forces equality of the two constituents.
No separation, packet cardinality or count-boundary outcome is supplied.
Galois packet covariance and anchor population remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalProjectorPacketSeparationR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55

private noncomputable instance subgroupFintype {A : Type} [Group A] [Finite A]
    (U : Subgroup A) : Fintype U := Fintype.ofFinite U

private theorem projected_value_eq {A H : Type} [Group A] [Finite A] [Group H]
    (chi : Irr A) (U : Subgroup A) (eta : Irr U)
    (j : H →* stabilizer U eta) (hdegree : eta.degree = 1) (b : H) :
    (OddDOriginalProjectorSeparationR54.projectorValue U eta chi
      (inclusion U eta (j b)) : ℂ) =
      Representation.character ((representation chi.realization.representation U eta).comp j) b := by
  have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
    map_natCast cyclotomicClosure.subtype k
  have hchi (n : A) : chi.realization.representation.character n = chi n :=
    congrFun chi.realization_character n
  have hcomp : Representation.character
      ((representation chi.realization.representation U eta).comp j) b =
      Representation.character (representation chi.realization.representation U eta) (j b) := rfl
  rw [hcomp]
  simpa only [OddDOriginalProjectorSeparationR54.projectorValue,
    IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_sum,
    hnat, Irr.closureValue_coe, hchi] using
      (GradedIsotypicTraceR2.character_formula
        chi.realization.representation U eta hdegree (j b)).symm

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
/-- Equality of the actual finite-subgroup projector values separates original
restriction constituents at every contributing pair, with weight one derived. -/
theorem original_projector_separation
    (chi : Packet N rho) (p : Pair) (hdegree : (theta p).degree = 1)
    (hp : Representation.character
      ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0)
    (psi : Irr N) (hpsi : Irr.LiesAbove N.subtype psi rho)
    (hvalues : ∀ b : B p,
      OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) psi
          (inclusion (U p) (theta p) (j p b)) =
        OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) chi.down.val
          (inclusion (U p) (theta p) (j p b))) :
    psi = chi.down.val := by
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  letI : Fintype (Index N rho U B theta j) := Fintype.ofFinite _
  obtain ⟨hne, hw⟩ := OddDOriginalWeightedOrbitPacketR56.original_index_weights
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  letI : Nonempty (Index N rho U B theta j) := hne
  obtain ⟨x, hxp, hxchi⟩ :=
    OddDOriginalContributingOrbitR57.nonzero_projector_index N rho U B theta j chi p hp
  rcases x with ⟨q, eta⟩
  change q = p at hxp
  subst q
  let psiP : Packet N rho := OrdinaryCharacterAction.selectedElement _ psi hpsi
  have hchar : Representation.character
      ((representation psi.realization.representation (U p) (theta p)).comp (j p)) =
        Representation.character
          ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) := by
    funext b
    exact (projected_value_eq psi (U p) (theta p) (j p) hdegree b).symm.trans
      ((congrArg (fun z : cyclotomicClosure => (z : ℂ)) (hvalues b)).trans
        (projected_value_eq chi.down.val (U p) (theta p) (j p) hdegree b))
  have hxpsi : OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j ⟨p, eta⟩ psiP := by
    change characterInnerProduct (eta.val : B p → ℂ)
      (Representation.character
        ((representation psi.realization.representation (U p) (theta p)).comp (j p))) ≠ 0
    rw [hchar]
    exact hxchi
  obtain ⟨c, hc, hu⟩ := OddDOriginalLiteralIncidenceR55.unique_packet
    N rho (fun y : Index N rho U B theta j => B y.1)
    (fun y => U y.1) (fun y => theta y.1) (fun y => j y.1) (fun y => y.2.val) hw ⟨p, eta⟩
  have he : psiP = chi := (hu _ hxpsi).trans (hu _ hxchi).symm
  exact congrArg (fun y : Packet N rho => y.down.val) he

end Feit.OddDOriginalProjectorPacketSeparationR57
