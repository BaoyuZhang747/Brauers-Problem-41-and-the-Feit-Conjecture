import Feit.OddDOriginalProjectorIrreducibilityR57

/-! Original case-B conclusion at every base pair in the actual geometric
orbit. Pull the SAME chi back along conjugation by g; literal pairing and
rho class invariance keep it in the SAME restriction packet. The reindexed
U/theta projector transports its actual irreducible character forward along
eB inverse. Combining this with the established contributing-orbit theorem
gives the original unique N-orbit together with irreducibility at every
contributing pair. All original geometry/quotient order4/refined-base lift,
Clifford scalar-index, Taylor dimension and component/dual dictionaries stay
explicit. No new arbitrary space, covariance, occurrence or irreducibility
outcome is an input. The larger stabilizer remains a separate attachment. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalAllProjectorsR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54

section Transport
variable {G Pair : Type} [Group G] [Finite G]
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

include hU hJ htheta in
private theorem transport_original_projector (p0 : Pair)
    (hbaseOrbit : ∀ p : Pair, ∃ g : G, g • p0 = p)
    (h0 : ∀ chi : Packet N rho,
      Representation.character
        ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) ≠ 0 →
      ∃ eta : Irr (B p0),
        Representation.character
          ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) =
            (eta : B p0 → ℂ) ∧
        Representation.IsIrreducible
          ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0))) :
    ∀ (chi : Packet N rho) (p : Pair),
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 →
      ∃ eta : Irr (B p),
        Representation.character
          ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) =
            (eta : B p → ℂ) ∧
        Representation.IsIrreducible
          ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) := by
  classical
  intro chi p hp
  obtain ⟨g, rfl⟩ := hbaseOrbit p
  let chi0 : Irr N := VirtualFiberProduct.pullbackIrr (MulAut.conjNormal g) chi.down.val
  have hmem : Irr.LiesAbove N.subtype chi0 rho := by
    have hr : (fun n : N => ((rho : G → ℂ) ∘ N.subtype) ((MulAut.conjNormal g) n)) =
        ((rho : G → ℂ) ∘ N.subtype) := by
      funext n
      exact rho.apply_conj (n : G) g
    have hc : (fun n : N => chi.down.val ((MulAut.conjNormal g) n)) =
        (chi0 : N → ℂ) := by
      funext n
      exact (VirtualFiberProduct.pullbackIrr_apply _ _ n).symm
    have he := VirtualFiberProduct.pairing_comp_equiv (MulAut.conjNormal g)
      (chi.down.val : N → ℂ) ((rho : G → ℂ) ∘ N.subtype)
    rw [hr, hc] at he
    change characterInnerProduct (chi0 : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [he]
    exact chi.down.property
  let c0 : Packet N rho := OrdinaryCharacterAction.selectedElement _ chi0 hmem
  have hchi (n : N) : chi.down.val ((MulAut.conjNormal g) n) = c0.down.val n :=
    (VirtualFiberProduct.pullbackIrr_apply _ _ n).symm
  have ht (b : B p0) := OddDOriginalProjectedTransportR55.projected_character_transport
    (U p0) (U (g • p0)) (theta p0) (theta (g • p0)) (MulAut.conjNormal g)
    (eU g p0) (eB g p0) (j p0) (j (g • p0)) (hU g p0) (hJ g p0) (htheta g p0)
    c0.down.val chi.down.val hchi b
  have hp0 : Representation.character
      ((representation c0.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) ≠ 0 := by
    intro hz
    apply hp
    funext b
    obtain ⟨b0, rfl⟩ := (eB g p0).surjective b
    exact (ht b0).trans (congrFun hz b0)
  obtain ⟨eta0, he0, _⟩ := h0 c0 hp0
  let eta : Irr (B (g • p0)) := VirtualFiberProduct.pullbackIrr (eB g p0).symm eta0
  have he : Representation.character
      ((representation chi.down.val.realization.representation (U (g • p0))
        (theta (g • p0))).comp (j (g • p0))) = (eta : B (g • p0) → ℂ) := by
    funext b
    obtain ⟨b0, rfl⟩ := (eB g p0).surjective b
    calc
      _ = Representation.character
          ((representation c0.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) b0 := ht b0
      _ = eta0 b0 := congrFun he0 b0
      _ = eta (eB g p0 b0) := by
        simp only [eta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]
  refine ⟨eta, he, ?_⟩
  letI : Representation.IsIrreducible eta.realization.representation := eta.realization.irreducible
  exact MatchedTensorNormal.isIrreducible_of_character_eq eta.realization.representation _
    (eta.realization_character.trans he.symm)
end Transport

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
/-- Every original restriction constituent has exactly one contributing
N-orbit of base pairs, and its literal projector at every contributing pair
has an actual irreducible character. -/
theorem original_contributing_irreducible_orbit [IsMulCommutative (G ⧸ N)]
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
    ∀ chi : Packet N rho, ∃ p : Pair,
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 ∧
      (∀ q : Pair,
        (Representation.character
          ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 ↔
          ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : Pair,
        Representation.character
          ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 →
        ∃ eta : Irr (B q),
          Representation.character
            ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) =
              (eta : B q → ℂ) ∧
          Representation.IsIrreducible
            ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q))) := by
  classical
  have h0 := OddDOriginalProjectorIrreducibilityR57.original_projector_irreducible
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
    ESep hE hB0 epsilon hepsilon hboundarySep hlift hcoordSep
  have hall := transport_original_projector N rho U B theta j eU eB hU hJ htheta p0 hbaseOrbit h0
  have horbit := OddDOriginalContributingOrbitR57.original_contributing_orbit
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
  intro chi
  obtain ⟨p, hp, hporbit⟩ := horbit chi
  exact ⟨p, hp, hporbit, hall chi⟩

end Feit.OddDOriginalAllProjectorsR57
