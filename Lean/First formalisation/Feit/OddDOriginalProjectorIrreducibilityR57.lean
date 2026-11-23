import Feit.OddDOriginalContributingOrbitR57
import Feit.OddDOriginalFiberSeparationR56

/-! Case-B irreducibility for every contributing ordinary restriction
constituent on the SAME rho|N projector. A nonzero coefficient supplies the
actual enriched index. The original packet equivalence and actual boundary
fibre separation exclude all other coefficients; the derived total weight
one bounds the remaining coefficient to one. This applies to every packet
constituent, without independently rechoosing the two Clifford characters.
The original refined-base lift, geometric quotient order4, scalar/index,
Taylor dimension and component/dual dictionaries remain explicit inputs.
Transport to arbitrary base pairs and the final stabilizer product are
separate subsequent applications, not claimed here. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalProjectorIrreducibilityR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54

section Projectors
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

private theorem irreducible_of_fiber_injective
    [Nonempty (Index N rho U B theta j)]
    (hw : ∀ x : Index N rho U B theta j,
      characterInnerProduct (x.2.val : B x.1 → ℂ)
        (Representation.character
          ((representation (rho.realization.representation.comp N.subtype)
            (U x.1) (theta x.1)).comp (j x.1))) = 1)
    (p : Pair) :
    letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
    ∀ (f : MulAction.orbitRel.Quotient N (Index N rho U B theta j) ≃ Packet N rho),
      (∀ x : Index N rho U B theta j,
        OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j x
          (f (Quotient.mk _ x))) →
      Function.Injective (fun eta : Occurring N rho U B theta j p =>
        (Quotient.mk _ (⟨p, eta⟩ : Index N rho U B theta j) :
          MulAction.orbitRel.Quotient N (Index N rho U B theta j))) →
      ∀ chi : Packet N rho,
        Representation.character
          ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 →
        ∃ eta : Irr (B p),
          Representation.character
            ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) =
              (eta : B p → ℂ) ∧
          Representation.IsIrreducible
            ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) := by
  classical
  letI := OddDOriginalEnrichedActionR55.action N rho U B theta j eU eB hU hJ htheta hB
  letI : Fintype (Index N rho U B theta j) := Fintype.ofFinite _
  intro f hf hfiber chi hp
  obtain ⟨⟨p', eta⟩, hbase, heta⟩ :=
    OddDOriginalContributingOrbitR57.nonzero_projector_index N rho U B theta j chi p hp
  dsimp only at hbase
  subst p'
  let P := (representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)
  let Q := (representation (rho.realization.representation.comp N.subtype)
    (U p) (theta p)).comp (j p)
  have hassign (y : Index N rho U B theta j)
      (hy : OddDOriginalOrbitPacketR56.indexIncidence N rho U B theta j y chi) :
      f (Quotient.mk _ y) = chi := by
    obtain ⟨c, hc, hu⟩ := OddDOriginalLiteralIncidenceR55.unique_packet
      N rho (fun z : Index N rho U B theta j => B z.1)
      (fun z => U z.1) (fun z => theta z.1) (fun z => j z.1) (fun z => z.2.val) hw y
    exact (hu _ (hf y)).trans (hu _ hy).symm
  have hetaAssign := hassign ⟨p, eta⟩ heta
  have hbound (xi : Irr (B p)) : OrdinaryVirtualExpansionR2.character P xi ≤
      OrdinaryVirtualExpansionR2.character Q xi :=
    OddDOriginalCaseBProjectedR55.projected_coefficient_le
      N rho chi.down.val chi.down.property (U p) (theta p) (j p) xi
  have hunique (xi : Irr (B p)) (hxi : OrdinaryVirtualExpansionR2.character P xi ≠ 0) :
      xi = eta.val := by
    have hn := OrdinaryVirtualExpansionR2.coefficient_nonnegative P xi
    have hb := hbound xi
    have hq : OrdinaryVirtualExpansionR2.character Q xi ≠ 0 := by omega
    have hqp : characterInnerProduct (xi : B p → ℂ) (Representation.character Q) ≠ 0 := by
      intro hz
      apply hq
      have hc := (OrdinaryVirtualExpansionR2.coefficient_pairing Q xi).trans hz
      exact_mod_cast hc
    have hpp : characterInnerProduct (xi : B p → ℂ) (Representation.character P) ≠ 0 := by
      intro hz
      apply hxi
      have hc := (OrdinaryVirtualExpansionR2.coefficient_pairing P xi).trans hz
      exact_mod_cast hc
    let xi' : Occurring N rho U B theta j p := ⟨xi, hqp⟩
    have hxAssign := hassign ⟨p, xi'⟩ hpp
    have he := hfiber (f.injective (hxAssign.trans hetaAssign.symm))
    exact congrArg Subtype.val he
  have htotal : OrdinaryVirtualExpansionR2.character Q eta.val = 1 := by
    have hc := (OrdinaryVirtualExpansionR2.coefficient_pairing Q eta.val).trans (hw ⟨p, eta⟩)
    exact_mod_cast hc
  have hen : OrdinaryVirtualExpansionR2.character P eta.val ≠ 0 := by
    intro hz
    apply heta
    change characterInnerProduct (eta.val : B p → ℂ) (Representation.character P) = 0
    rw [← OrdinaryVirtualExpansionR2.coefficient_pairing P eta.val, hz, Int.cast_zero]
  have hsingle : OrdinaryVirtualExpansionR2.character P = Finsupp.single eta.val 1 := by
    ext xi
    by_cases he : xi = eta.val
    · subst xi
      have hn := OrdinaryVirtualExpansionR2.coefficient_nonnegative P eta.val
      have hb := hbound eta.val
      rw [htotal] at hb
      simp only [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_eq_of_ne he]
      by_contra hn
      exact he (hunique xi hn)
  have hchar : Representation.character P = (eta.val : B p → ℂ) := by
    rw [← OrdinaryVirtualExpansionR2.character_values P, hsingle,
      VirtualCharacter.character_single]
    simp only [Int.cast_one, one_mul]
  refine ⟨eta.val, hchar, ?_⟩
  letI : Representation.IsIrreducible eta.val.realization.representation := eta.val.realization.irreducible
  apply MatchedTensorNormal.isIrreducible_of_character_eq eta.val.realization.representation P
  exact eta.val.realization_character.trans hchar.symm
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
/-- Every nonzero original packet projector at the specified base is
irreducible. No coefficient, support uniqueness or irreducibility is supplied. -/
theorem original_projector_irreducible [IsMulCommutative (G ⧸ N)]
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
    ∀ chi : Packet N rho,
      Representation.character
        ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) ≠ 0 →
      ∃ eta : Irr (B p0),
        Representation.character
          ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) =
            (eta : B p0 → ℂ) ∧
        Representation.IsIrreducible
          ((representation chi.down.val.realization.representation (U p0) (theta p0)).comp (j p0)) := by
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
  have hNker : N ≤ q.ker := by rw [hker]; exact le_sup_left
  have hfiber := OddDOriginalFiberSeparationR56.original_fiber_quotient_injective
    N rho U B theta j eU eB hU hJ htheta hB p0 F Z ESep hZ z0 volume delta
    hF hE phi B0 hB0 himage q hNker epsilon hepsilon hboundarySep hlift hcoordSep
  exact irreducible_of_fiber_injective
    N rho U B theta j eU eB hU hJ htheta hB hw p0 f hf hfiber

end Feit.OddDOriginalProjectorIrreducibilityR57
