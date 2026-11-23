import Feit.OddDOriginalOrbitPacketEquivR56
import Feit.OddDOriginalCaseBProjectedR55

/-! The unique contributing base orbit in odd_d_equal_cusps.tex334-347.
Every nonzero literal chi-projector has an actual ordinary coefficient.
The retained injective projector map places that coefficient inside the
SAME rho-projector, constructing the enriched occurring index. The already
proved original N-orbit packet equivalence therefore gives one and only one
contributing N-orbit of base pairs for every restriction constituent.
No occurrence/hcover, projected covariance, weight, packet cardinality or
orbit-equivalence outcome is an original input. The actual original geometry,
quotient order4, Clifford scalar/index, Taylor dimension and component/dual
dictionary remain explicit. This does not populate those original models. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalContributingOrbitR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54

section Projectors
variable {G Pair : Type} [Group G] [Finite G]
  (N : Subgroup G) [N.Normal] (rho : Irr G)
  (U B : Pair → Subgroup N) (theta : ∀ p, Irr (U p))
  (j : ∀ p, B p →* stabilizer (U p) (theta p))

/-- Nonzero contribution of the literal chi-projector supplies an actual
occurring enriched index of the SAME rho-projector. -/
theorem nonzero_projector_index (chi : Packet N rho) (p : Pair)
    (hp : Representation.character
      ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0) :
    ∃ x : Index N rho U B theta j, x.1 = p ∧
      OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x chi := by
  classical
  let P := (representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)
  let Q := (representation (rho.realization.representation.comp N.subtype)
    (U p) (theta p)).comp (j p)
  have hex : ∃ eta : Irr (B p), OrdinaryVirtualExpansionR2.character P eta ≠ 0 := by
    by_contra! hz
    have hv : OrdinaryVirtualExpansionR2.character P = 0 := by
      ext eta
      exact hz eta
    apply hp
    rw [← OrdinaryVirtualExpansionR2.character_values P, hv,
      VirtualCharacter.character_zero]
  obtain ⟨eta, heta⟩ := hex
  have hn := OrdinaryVirtualExpansionR2.coefficient_nonnegative P eta
  have hle := OddDOriginalCaseBProjectedR55.projected_coefficient_le
    N rho chi.down.val chi.down.property (U p) (theta p) (j p) eta
  change OrdinaryVirtualExpansionR2.character P eta ≤
    OrdinaryVirtualExpansionR2.character Q eta at hle
  have hq : OrdinaryVirtualExpansionR2.character Q eta ≠ 0 := by omega
  have hpPair : characterInnerProduct (eta : B p → ℂ) (Representation.character P) ≠ 0 := by
    intro hz
    have hc := (OrdinaryVirtualExpansionR2.coefficient_pairing P eta).trans hz
    apply heta
    exact_mod_cast hc
  have hqPair : characterInnerProduct (eta : B p → ℂ) (Representation.character Q) ≠ 0 := by
    intro hz
    have hc := (OrdinaryVirtualExpansionR2.coefficient_pairing Q eta).trans hz
    apply hq
    exact_mod_cast hc
  exact ⟨⟨p, ⟨eta, hqPair⟩⟩, rfl, hpPair⟩

/-- Actual enriched incidence cannot occur in a zero projected character. -/
theorem incidence_projector_nonzero (x : Index N rho U B theta j) (chi : Packet N rho)
    (hx : OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x chi) :
    Representation.character
      ((representation chi.down.val.realization.representation
        (U x.1) (theta x.1)).comp (j x.1)) ≠ 0 := by
  intro hz
  apply hx
  change characterInnerProduct (x.2.val : B x.1 → ℂ) _ = 0
  rw [hz]
  simp [characterInnerProduct]

variable [Finite Pair] [MulAction G Pair]
  (eU : ∀ (g : G) (p : Pair), U p ≃* U (g • p))
  (eB : ∀ (g : G) (p : Pair), B p ≃* B (g • p))
  (hU : ∀ g p (u : U p), (eU g p u : N) = (MulAut.conjNormal g) (u : N))
  (hJ : ∀ g p (b : B p), inclusion (U (g • p)) (theta (g • p))
    (j (g • p) (eB g p b)) =
      (MulAut.conjNormal g) (inclusion (U p) (theta p) (j p b)))
  (htheta : ∀ g p (u : U p), theta (g • p) (eU g p u) = theta p u)
  (hB : ∀ g p (b : B p), (eB g p b : N) = (MulAut.conjNormal g) (b : N))

private theorem contributing_orbit_of_literal_equiv
    [Nonempty (Index N rho U B theta j)]
    (hw : ∀ x : Index N rho U B theta j,
      characterInnerProduct (x.2.val : B x.1 → ℂ)
        (Representation.character
          ((representation (rho.realization.representation.comp N.subtype)
            (U x.1) (theta x.1)).comp (j x.1))) = 1) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∀ (f : MulAction.orbitRel.Quotient N (Index N rho U B theta j) ≃ Packet N rho),
      (∀ x : Index N rho U B theta j,
        OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x
          (f (Quotient.mk _ x))) →
      ∀ chi : Packet N rho, ∃ p : Pair,
        Representation.character
          ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 ∧
        ∀ q : Pair,
          (Representation.character
            ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 ↔
            ∃ n : N, (n : G) • p = q) := by
  classical
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  letI : Fintype (Index N rho U B theta j) := Fintype.ofFinite _
  intro f hf chi
  obtain ⟨x, hx⟩ := Quotient.exists_rep (f.symm chi)
  have hfx : f (Quotient.mk _ x) = chi := by rw [hx, f.apply_symm_apply]
  have hxinc : OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x chi := by
    simpa only [hfx] using hf x
  refine ⟨x.1, incidence_projector_nonzero N rho U B theta j x chi hxinc, ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨y, hybase, hyinc⟩ := nonzero_projector_index N rho U B theta j chi q hq
    obtain ⟨c, hc, hu⟩ := OddDOriginalLiteralIncidenceR55.unique_packet
      N rho (fun z : Index N rho U B theta j => B z.1)
      (fun z => U z.1) (fun z => theta z.1) (fun z => j z.1) (fun z => z.2.val) hw y
    have he : f (Quotient.mk _ y) = f (Quotient.mk _ x) :=
      ((hu _ (hf y)).trans (hu _ hyinc).symm).trans hfx.symm
    have hr : MulAction.orbitRel N (Index N rho U B theta j) y x :=
      Quotient.exact (f.injective he)
    obtain ⟨n, hn⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hr)
    refine ⟨n, ?_⟩
    have hb := congrArg (fun z : Index N rho U B theta j => z.1) hn
    exact hb.trans hybase
  · rintro ⟨n, rfl⟩
    have hninc := OddDOriginalOrbitPacketR56.incidence_transport
      N rho U B theta j eU eB hU hJ htheta hB (n : G) x chi chi
      (by
        intro b
        have he : (MulAut.conjNormal (n : G)) b = n * b * n⁻¹ := by
          apply Subtype.ext
          rfl
        rw [he]
        exact chi.down.val.apply_conj b n) hxinc
    exact incidence_projector_nonzero N rho U B theta j ((n : G) • x) chi hninc
end Projectors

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
/-- Every actual restriction constituent contributes on exactly one N-orbit
of the original base pairs. Occurrence and orbit uniqueness are derived. -/
theorem original_contributing_orbit [IsMulCommutative (G ⧸ N)]
    (x : Index N rho U B theta j)
    {CCount D : Type*} [Group CCount] [Group D] {sCount : ℕ}
    (FCount : CCount →* CCount) (ZCount : Subgroup CCount) (hZCount : ZCount ≤ Subgroup.center CCount)
    (KCount : Subgroup CCount) (z0Count : CCount)
    (volumeCount : (Fin (2 * sCount) → ZMod 2) → CCount)
    (deltaCount : Fin (2 * sCount) → ZMod 2)
    (hdeltaEvenCount : (∑ k, deltaCount k) = 0)
    (hFCount : ∀ v, (∑ k, v k) = 0 →
      FCount (volumeCount v) = z0Count ^ (dot deltaCount v).val * volumeCount v)
    (hcommCount : ∀ v w, (∑ k, v k) = 0 → (∑ k, w k) = 0 →
      ⁅volumeCount v, volumeCount w⁆ = z0Count ^ (dot v w).val)
    (i : G →* CCount) (hi : Function.Injective i) (q : G →* D)
    (hcoord : ∀ g, move N rho U B theta j eU eB hU hJ htheta g x = x →
      ∃ v : Fin (2 * sCount) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ ZCount, i g = volumeCount v * z)
    (obstruction : KCount →* D)
    (hboundary : ∀ g (v : Fin (2 * sCount) → ZMod 2), (∑ k, v k) = 0 →
      ∀ z ∈ ZCount, i g = volumeCount v * z → ∀ a : KCount,
        (a : CCount) = FCount (volumeCount v) * (volumeCount v)⁻¹ → q g = obstruction a)
    (c0Count hCount : Subgroup.center ((B x.1).map N.subtype))
    (hfaith : (OddDOriginalEnrichedStabilizerR55.ambientCharacter
      N rho U B theta j x).realization.centralCharacter c0Count ≠ 1)
    (hbaseCount : i ((c0Count : (B x.1).map N.subtype) : G) = z0Count)
    (hvolumeCount : i ((hCount : (B x.1).map N.subtype) : G) = volumeCount deltaCount)
    (T : Subgroup G) (hker : q.ker = N ⊔ T) (hT : T ≤ Subgroup.center G)
    (hfixBase : ∀ t ∈ T, t • x.1 = x.1)
    (hq : Function.Surjective q) (hD : Nat.card D = 4)
    {AComp OComp JComp ZComp DComp : Type*}
    [Group AComp] [Group ZComp] [Group DComp]
    [MulAction AComp (OComp × OComp × JComp)]
    (kComp gComp : AComp) (graphComp : OComp → OComp) (dualComp : JComp → JComp)
    (oddComp : Bool) (cusp : OComp) (staircase : JComp)
    (hcoordinates : Function.Bijective
      (OddDOriginalComponentTwistsR55.componentWord kComp gComp))
    (hkComp : ∀ (u v : OComp) (t : JComp),
      kComp • (u, v, t) = (graphComp u, graphComp v, t))
    (hgComp : ∀ (u v : OComp) (t : JComp), gComp • (u, v, t) =
      (if oddComp then graphComp v else v, u, dualComp t))
    (hcusp : graphComp cusp = cusp) (hstaircase : dualComp staircase = staircase)
    (iota : ZComp →* DComp) (FComp : MulAut DComp) (semi : DComp)
    (lineEquiv : ZComp ≃* (G ⧸ N →* ℂˣ))
    (scalar : AComp →* ZComp) (representative : AComp → DComp)
    (character : DComp → (OComp × OComp × JComp) → Irr G)
    (hfixedComp : ∀ a, FComp (representative a) = representative a)
    (hrepresentative : ∀ a,
      representative a * semi * (representative a)⁻¹ = iota (scalar a) * semi)
    (hconjugation : ∀ a, FComp (representative a) = representative a → ∀ label,
      character (representative a * semi * (representative a)⁻¹) (a • label) =
        character semi label)
    (hcentralComp : ∀ z label g,
      character (iota z * semi) label g =
        (lineEquiv z (QuotientGroup.mk' N g) : ℂ) * character semi label g)
    (hclass : ∀ z label,
      (character semi label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)) =
        character semi label → ∃ u : DComp, u * (iota z * semi) * u⁻¹ = semi)
    (hscalarNormalForm : ∀ z : ZComp,
      (∃ u : DComp, u * (iota z * semi) * u⁻¹ = semi) → ∃ a : AComp, scalar a = z)
    (hscalarInjective : Function.Injective scalar)
    (hcharacter : character semi (cusp, cusp, staircase) = rho) :
    ∀ chi : Packet N rho, ∃ p : Pair,
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 ∧
      ∀ q : Pair,
        (Representation.character
          ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 ↔
          ∃ n : N, (n : G) • p = q) := by
  classical
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  obtain ⟨hne, hw⟩ := OddDOriginalWeightedOrbitPacketR56.original_index_weights
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
  letI : Nonempty (Index N rho U B theta j) := hne
  obtain ⟨f, hf⟩ := OddDOriginalOrbitPacketEquivR56.original_quotient_packet_equiv
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit x
    FCount ZCount hZCount KCount z0Count volumeCount deltaCount hdeltaEvenCount
    hFCount hcommCount i hi q hcoord obstruction hboundary
    c0Count hCount hfaith hbaseCount hvolumeCount T hker hT hfixBase hq hD
    kComp gComp graphComp dualComp oddComp cusp staircase hcoordinates hkComp hgComp
    hcusp hstaircase iota FComp semi lineEquiv scalar representative character
    hfixedComp hrepresentative hconjugation hcentralComp hclass hscalarNormalForm
    hscalarInjective hcharacter
  exact contributing_orbit_of_literal_equiv
    N rho U B theta j eU eB hU hJ htheta hB hw f hf

end Feit.OddDOriginalContributingOrbitR57
