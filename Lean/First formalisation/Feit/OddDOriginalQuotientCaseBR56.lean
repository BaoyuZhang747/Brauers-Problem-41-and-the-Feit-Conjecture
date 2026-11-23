import Feit.OddDOriginalOrbitPacketEquivR56
import Feit.OddDOriginalFiberSeparationR56
import Feit.OddDOriginalCaseBProjectedR55

/-! Original case-B projected characters on the SAME rho|N U/theta space.
The actual orbit-packet equivalence and centralizer boundary separation
replace the old arbitrary representative E and hcard. The literal original
Clifford/Taylor/Lang pair supplies the two characters and weights; constructed
rational coordinates supply their two indices. Projected uniqueness excludes
the other summand, giving each actual character and irreducibility.
All original geometric/refined-base/component/Jordan applicability remains
explicit. No supplied projected sum, weight, index separation or equivalence. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators commutatorElement
namespace Feit.OddDOriginalQuotientCaseBR56
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54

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
/-- Select both original E^F characters and their distinct packet
constituents, with exact projected equality and irreducibility. -/
theorem original_projected_characters [IsMulCommutative (G ⧸ N)]
    (x : Index N rho U B theta j)
    {CCount : Type*} {D : Type} [Group CCount] [Group D] {sCount : ℕ}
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
    (hcharacter : character semi (cusp, cusp, staircase) = rho)
    (ESep : Subgroup C)
    (hE : ∀ v, (∑ k, v k) = 0 → volume v ∈ ESep)
    (hB0 : B0 = ESep.comap (F.eqLocus (MonoidHom.id C)).subtype)
    (epsilon : D) (hepsilon : epsilon ≠ 1)
    (hboundarySep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∀ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 →
      ∀ z ∈ Z, (c : C) = volume v * z → q (phi c) = epsilon ^ (dot delta v).val)
    (hlift : ∀ n : N, (n : G) • p0 = p0 →
      ∃ c : F.eqLocus (MonoidHom.id C), phi c = (n : G))
    (hcoordSep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∃ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, (c : C) = volume v * z) :
    let e0 := OddDOriginalRationalCoordinatesR55.subgroupEquiv N B p0 phi hphi B0 himage
    let j0 := (j p0).comp e0.toMonoidHom
    ∃ (xi : Fin 2 → Irr B0) (chi : Fin 2 → Packet N rho),
      Function.Injective xi ∧ Function.Injective chi ∧
      (∀ k, (xi k).degree = d) ∧
      (∀ k, Representation.character
        ((representation (chi k).down.val.realization.representation (U p0) (theta p0)).comp j0) =
          (xi k : B0 → ℂ) ∧
        Representation.IsIrreducible
          ((representation (chi k).down.val.realization.representation (U p0) (theta p0)).comp j0)) := by
  classical
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  let e0 := OddDOriginalRationalCoordinatesR55.subgroupEquiv N B p0 phi hphi B0 himage
  let j0 : B0 →* stabilizer (U p0) (theta p0) := (j p0).comp e0.toMonoidHom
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
  have hNker : N ≤ q.ker := by rw [hker]; exact le_sup_left
  have hfiber := OddDOriginalFiberSeparationR56.original_fiber_quotient_injective
    N rho U B theta j eU eB hU hJ htheta hB p0 F Z ESep hZ z0 volume delta
    hF hE phi B0 hB0 himage q hNker epsilon hepsilon hboundarySep hlift hcoordSep
  have hj0 (b : B0) : phi (b : F.eqLocus (MonoidHom.id C)) =
      ((inclusion (U p0) (theta p0) (j0 b) : N) : G) := by
    change phi (b : F.eqLocus (MonoidHom.id C)) =
      ((inclusion (U p0) (theta p0) (j p0 (e0 b)) : N) : G)
    rw [hJbase]
    exact (OddDOriginalRationalCoordinatesR55.subgroupEquiv_val
      N B p0 phi hphi B0 himage b).symm
  obtain ⟨r, xi0, xi1, hdeg0, hdeg1, hne, hsum, hone, htwo, hswap⟩ :=
    OddDOriginalLiteralMultiplicityR55.exists_literal_multiplicity_free_pair
      F N rho (U p0) (theta p0) phi a hlabel hconj Z hZ z0 hz0 hz02 volume delta
      hdeltaEven hdelta hF hcommVolume hLang B0 j0 hj0 z lambda hscalar hcomm hpair
      d hindex c0 hnegative h hbase hvolume htotal
  let xi : Fin 2 → Irr B0 := fun k => if k = 0 then Irr.ofOrdinary xi0 else Irr.ofOrdinary xi1
  have hxi : Function.Injective xi := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · rfl
    · exact (hne ((Irr.ofOrdinary_eq_iff xi0 xi1).mp hkl)).elim
    · exact (hne ((Irr.ofOrdinary_eq_iff xi0 xi1).mp hkl.symm)).elim
    · rfl
  have hweight (k : Fin 2) : characterInnerProduct (xi k : B0 → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) (U p0) (theta p0)).comp j0)) = 1 := by
    fin_cases k
    · exact hone
    · exact htwo
  have hrep := OddDOriginalLiteralMultiplicityR55.originalAction_restrict
    N rho (U p0) (theta p0) phi a hlabel hconj B0 j0 hj0
  have hocc (k : Fin 2) : characterInnerProduct (xi k : B0 → ℂ)
      (Representation.character
        ((OddDOriginalLiteralMultiplicityR55.originalAction
          N rho (U p0) (theta p0) phi a hlabel hconj).comp B0.subtype)) ≠ 0 := by
    rw [hrep, hweight]
    exact one_ne_zero
  let eta : Fin 2 → Occurring N rho U B theta j p0 := fun k =>
    (OddDOriginalRationalCoordinatesR55.occurringEquiv N rho U B theta j p0 phi hphi
      B0 himage a hlabel hconj hJbase).symm ⟨xi k,hocc k⟩
  have heta (k : Fin 2) (b : B0) : (eta k).val (e0 b) = xi k b := by
    change VirtualFiberProduct.pullbackIrr e0.symm (xi k) (e0 b) = xi k b
    simp only [VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
  have hetaInj : Function.Injective eta := by
    intro k l he
    apply hxi
    apply Irr.ext
    intro b
    exact (heta k b).symm.trans
      ((congrArg (fun t : Occurring N rho U B theta j p0 => t.val (e0 b)) he).trans (heta l b))
  let chi : Fin 2 → Packet N rho := fun k =>
    f (Quotient.mk _ (⟨p0,eta k⟩ : Index N rho U B theta j))
  have hchi : Function.Injective chi := by
    intro k l hkl
    apply hetaInj
    apply hfiber
    exact f.injective hkl
  have hp (k : Fin 2) (psi : Irr N) :=
    OddDOriginalProjectedTransportR55.projected_pairing_transport
      (U p0) (U p0) (theta p0) (theta p0) (MulEquiv.refl N)
      (MulEquiv.refl (U p0)) e0 j0 (j p0)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      psi psi (fun _ => rfl) (xi k) (eta k).val (heta k)
  have hfirst (k : Fin 2) : characterInnerProduct (xi k : B0 → ℂ)
      (Representation.character
        ((representation (chi k).down.val.realization.representation (U p0) (theta p0)).comp j0)) ≠ 0 := by
    have hi := hf (⟨p0,eta k⟩ : Index N rho U B theta j)
    change characterInnerProduct ((eta k).val : B p0 → ℂ) _ ≠ 0 at hi
    rwa [hp k (chi k).down.val] at hi
  have hzero (k l : Fin 2) (hkl : k ≠ l) : characterInnerProduct (xi l : B0 → ℂ)
      (Representation.character
        ((representation (chi k).down.val.realization.representation (U p0) (theta p0)).comp j0)) = 0 := by
    by_contra hn
    obtain ⟨psi, _hc, _hm, hu⟩ :=
      OddDOriginalProjectedPacketR55.exists_unique_projected_packet
        N.subtype rho (U p0) (theta p0) j0 (xi l) (hweight l)
    have hk := hu (chi k).down.val (chi k).down.property hn
    have hl := hu (chi l).down.val (chi l).down.property (hfirst l)
    have he : chi k = chi l := by
      apply OrdinaryCharacterAction.selectedCharacter_injective
      exact hk.trans hl.symm
    exact hkl (hchi he)
  refine ⟨xi,chi,hxi,hchi,?_,?_⟩
  · intro k
    fin_cases k
    · change (Irr.ofOrdinary xi0).degree = d
      simpa only [Irr.degree_ofOrdinary] using hdeg0
    · change (Irr.ofOrdinary xi1).degree = d
      simpa only [Irr.degree_ofOrdinary] using hdeg1
  · have hsum' : Representation.character
        ((representation (rho.realization.representation.comp N.subtype) (U p0) (theta p0)).comp j0) =
        (fun b => xi 0 b + xi 1 b) := hsum
    have h0 := OddDOriginalCaseBProjectedR55.projected_character_of_two
      N rho (chi 0).down.val (chi 0).down.property (U p0) (theta p0) j0
      (xi 0) (xi 1) hsum' (hfirst 0) (hzero 0 1 (by decide))
    have hs : Representation.character
        ((representation (rho.realization.representation.comp N.subtype) (U p0) (theta p0)).comp j0) =
        (fun b => xi 1 b + xi 0 b) := by simpa only [add_comm] using hsum'
    have h1 := OddDOriginalCaseBProjectedR55.projected_character_of_two
      N rho (chi 1).down.val (chi 1).down.property (U p0) (theta p0) j0
      (xi 1) (xi 0) hs (hfirst 1) (hzero 1 0 (by decide))
    intro k
    fin_cases k
    · exact h0
    · exact h1

end Feit.OddDOriginalQuotientCaseBR56
