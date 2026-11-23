import Feit.OddDOriginalPrescribedActorR57
import Feit.OddDOriginalProjectorPacketSeparationR57
import Feit.OriginalCentralTwistPacketR57
import Feit.ConstituentCentralCharacterR6

/-! The original beta anchor, reverse field inclusion and matched pair on ONE
PrescribedActor witness. The actual center embeds in the same lower stabilizer;
constituent central characters and central traces derive its scalar anchor.
The precise upstream kappa-fixed central-twist contract gives same-rho packet
stability. Retained projector separation then supplies the missing field bound.
Original geometry, properness, actual Brauer inputs and canonical applicability
remain explicit. No theta-fixity, central-anchor scalar or field outcome is input. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalBetaAnchorMatchedR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54
open SelectorStabilizerGeometryR2

private noncomputable instance subgroupFintype {A : Type} [Group A] [Finite A]
    (U : Subgroup A) : Fintype U := Fintype.ofFinite U

private instance realizationIrreducible {A : Type} [Group A] (chi : Irr A) :
    Representation.IsIrreducible chi.realization.representation := chi.realization.irreducible

private instance realizationNontrivial {A : Type} [Group A] (chi : Irr A) :
    Nontrivial (Fin chi.realization.dimension → ℂ) := by
  letI : Nontrivial chi.realization.representation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) _
  exact chi.realization.representation.asModuleEquiv.symm.nontrivial

private def centerPoint {A : Type} [Group A] (U : Subgroup A) (theta : Irr U)
    (z : Subgroup.center A) : Subgroup.center (originalLower U theta) := by
  have hz (n : A) : (z : A) * n * (z : A)⁻¹ = n := by
    rw [← (Subgroup.mem_center_iff.mp z.property n), mul_inv_cancel_right]
  have hn : (z : A) ∈ Subgroup.normalizer (U : Set A) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro n
    rw [hz n]
  have hf : (⟨z, hn⟩ : Subgroup.normalizer (U : Set A)) ∈ stabilizer U theta := by
    change Irr.automorphism (U.normalizerMonoidHom ⟨z, hn⟩) theta = theta
    apply (Irr.automorphism_eq_self_iff _ theta).mpr
    intro u
    apply congrArg theta
    apply Subtype.ext
    change (z : A) * (u : A) * (z : A)⁻¹ = u
    exact hz u
  let v : stabilizer U theta := ⟨⟨z, hn⟩, hf⟩
  refine ⟨⟨z, ⟨v, rfl⟩⟩, ?_⟩
  apply Subgroup.mem_center_iff.mpr
  intro m
  apply Subtype.ext
  change (m : A) * (z : A) = (z : A) * (m : A)
  exact Subgroup.mem_center_iff.mp z.property m

private theorem central_anchor {A : Type} [Group A] [Finite A]
    (U : Subgroup A) (theta : Irr U) (chi : Irr A)
    (beta : Irr (originalLower U theta))
    (hAbove : Irr.LiesAbove (originalLower U theta).subtype beta chi)
    (z : Subgroup.center A) :
    beta.closureValue (centerPoint U theta z).val =
      (beta.degree : cyclotomicClosure) *
        (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure) := by
  have hk := ConstituentCentralCharacterR6.centralCharacter_eq
    (originalLower U theta).subtype beta chi hAbove (centerPoint U theta z) z rfl
  have hc := beta.realization.character_center (centerPoint U theta z)
  rw [hk] at hc
  have hc' : beta (centerPoint U theta z).val =
      (beta.degree : ℂ) * (chi.realization.centralCharacter z : ℂ) := by
    simpa only [Irr.realization_character, Irr.degree] using hc
  have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
    map_natCast cyclotomicClosure.subtype k
  apply Subtype.ext
  simpa only [IntermediateField.coe_mul, hnat, Irr.closureValue_coe,
    LinearCharacterGalois.closure_coe] using hc'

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
/-- On the same prescribed original witness, the actual central-twist contract
gives the full beta field and the retained matched pair. -/
theorem original_beta_anchor_matched [IsMulCommutative (G ⧸ N)]
    {HReg TReg : Type} [Group HReg] [CommGroup TReg]
    (jReg : Subgroup.center HReg →* TReg) (FHReg : HReg →* HReg) (FTReg : TReg →* TReg)
    (zReg omegaReg : Subgroup.center HReg)
    (hzReg : zReg ≠ 1) (hzzReg : zReg * zReg = 1)
    (hwReg : omegaReg ≠ 1) (hwzReg : omegaReg ≠ zReg)
    (hwordsReg : Function.Surjective (OddDOriginalDiagonalQuotientR57.centreWord zReg omegaReg))
    (hHzReg : FHReg (zReg : HReg) = zReg)
    (hHwReg : FHReg (omegaReg : HReg) = omegaReg)
    (hTzReg : FTReg (jReg zReg) = jReg zReg)
    (hTwReg : FTReg (jReg omegaReg) = jReg omegaReg)
    (hLangHReg : ∀ a : HReg, ∃ b : HReg, FHReg b * b⁻¹ = a)
    (hLangTReg : ∀ a : TReg, ∃ b : TReg, FTReg b * b⁻¹ = a)
    (modelReg : G ≃* CentralQuotientFixedObstruction.targetFixed
      (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FHReg.prodMap FTReg)
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg))
    (hNReg : N = (OddDOriginalDiagonalQuotientR57.spinImage jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comap modelReg.toMonoidHom)
    (x : Index N rho U B theta j)
    {CCount : Type*} [Group CCount] {sCount : ℕ}
    (FCount : CCount →* CCount) (ZCount : Subgroup CCount) (hZCount : ZCount ≤ Subgroup.center CCount)
    (KCount : Subgroup CCount) (z0Count : CCount)
    (volumeCount : (Fin (2 * sCount) → ZMod 2) → CCount)
    (deltaCount : Fin (2 * sCount) → ZMod 2)
    (hdeltaEvenCount : (∑ k, deltaCount k) = 0)
    (hFCount : ∀ v, (∑ k, v k) = 0 →
      FCount (volumeCount v) = z0Count ^ (dot deltaCount v).val * volumeCount v)
    (hcommCount : ∀ v w, (∑ k, v k) = 0 → (∑ k, w k) = 0 →
      ⁅volumeCount v, volumeCount w⁆ = z0Count ^ (dot v w).val)
    (i : G →* CCount) (hi : Function.Injective i)
    (q : G →* OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
    (hqReg : q = (OddDOriginalDiagonalQuotientR57.boundary jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comp modelReg.toMonoidHom)
    (hcoord : ∀ g, move N rho U B theta j eU eB hU hJ htheta g x = x →
      ∃ v : Fin (2 * sCount) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ ZCount, i g = volumeCount v * z)
    (hfixedCount : ∀ g, FCount (i g) = i g)
    (iCCount : CCount →* (HReg × TReg) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
    (hmodelCount : ∀ g, (modelReg g).val = iCCount (i g))
    (hcovCount : ∀ c, iCCount (FCount c) = CentralQuotientFixedObstruction.quotientEndomorphism
      (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FHReg.prodMap FTReg)
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg) (iCCount c))
    (hcentreCount : iCCount z0Count = OddDOriginalBoundaryCoordinatesR57.spin jReg (zReg : HReg))
    (volumeHCount : (Fin (2*sCount) → ZMod 2) → HReg)
    (hvolumeHCount : ∀ v, (∑ k, v k) = 0 →
      iCCount (volumeCount v) = OddDOriginalBoundaryCoordinatesR57.spin jReg (volumeHCount v))
    (hZtorusCount : ∀ c ∈ ZCount, ∃ t : TReg,
      iCCount c = QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (1,t))
    (kSpinCount : KCount →* Subgroup.center HReg)
    (hKSpinCount : ∀ a : KCount,
      iCCount (a : CCount) = OddDOriginalBoundaryCoordinatesR57.spin jReg (kSpinCount a : HReg))
    (c0Count hCount : Subgroup.center ((B x.1).map N.subtype))
    (hfaith : (OddDOriginalEnrichedStabilizerR55.ambientCharacter
      N rho U B theta j x).realization.centralCharacter c0Count ≠ 1)
    (hbaseCount : i ((c0Count : (B x.1).map N.subtype) : G) = z0Count)
    (hvolumeCount : i ((hCount : (B x.1).map N.subtype) : G) = volumeCount deltaCount)
    (T : Subgroup G)
    (hTReg : T = (OddDOriginalDiagonalQuotientR57.torusImage jReg FHReg FTReg
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)).comap modelReg.toMonoidHom)
    (hfixBase : ∀ t ∈ T, t • x.1 = x.1)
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
    (hjReg : Function.Injective jReg)
    (iCReg : C →* (HReg × TReg) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)
    (hmodelCReg : ∀ c : F.eqLocus (MonoidHom.id C), (modelReg (phi c)).val = iCReg c)
    (hcovCReg : ∀ c, iCReg (F c) = CentralQuotientFixedObstruction.quotientEndomorphism
      (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (FHReg.prodMap FTReg)
      (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg) (iCReg c))
    (hcentreCReg : iCReg z0 = OddDOriginalBoundaryCoordinatesR57.spin jReg (zReg : HReg))
    (volumeHReg : (Fin (2*s) → ZMod 2) → HReg)
    (hvolumeHReg : ∀ v, (∑ k, v k) = 0 →
      iCReg (volume v) = OddDOriginalBoundaryCoordinatesR57.spin jReg (volumeHReg v))
    (hZtorusReg : ∀ c ∈ Z, ∃ t : TReg,
      iCReg c = QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel jReg) (1,t))
    (hlift : ∀ n : N, (n : G) • p0 = p0 →
      ∃ c : F.eqLocus (MonoidHom.id C), phi c = (n : G))
    (hcoordSep : ∀ c : F.eqLocus (MonoidHom.id C),
      ∃ v : Fin (2*s) → ZMod 2, (∑ k, v k) = 0 ∧
        ∃ z ∈ Z, (c : C) = volume v * z)
    [MulAction (MulAut N) Pair]
    (hmapAut : ∀ (a : MulAut N) (p : Pair) (n : N), a n ∈ U (a • p) ↔ n ∈ U p)
    (hthetaAut : ∀ (a : MulAut N) (p : Pair) (u : U p),
      theta (a • p) (OddDOriginalPairActorR54.pairEquiv U hmapAut a p u) = theta p u)
    (hinner : ∀ (n : N) (p : Pair), (MulAut.conj n) • p = (n : G) • p)
    (hdegree : ∀ p : Pair, (theta p).degree = 1)
    (chi : Packet N rho)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hTwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z :
          cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z :
            cyclotomicClosure)) →
        ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
          Irr.galoisConjugate hG sigma rho = rho.twist nu)
    (hproper : ∀ p : Pair,
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 →
        originalLower (U p) (theta p) < ⊤)
    (hOmega : BrauerRealisationInput (ArbitrarySelectorCoverR33.Cover chi.down.val
      chi.down.val.realization.representation
      (fun n => congrFun chi.down.val.realization_character n)))
    (hLower : ∀ p : Pair,
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 →
        BrauerRealisationInput (ArbitrarySelectorCoverR33.lower chi.down.val
          chi.down.val.realization.representation
          (fun n => congrFun chi.down.val.realization_character n) (U p) (theta p))) :
    ∃ p : Pair,
      Representation.character
        ((representation chi.down.val.realization.representation (U p) (theta p)).comp (j p)) ≠ 0 ∧
      (∀ q : Pair,
        (Representation.character
          ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 ↔
          ∃ n : N, (n : G) • p = q)) ∧
      (∀ q : Pair,
        Representation.character
          ((representation chi.down.val.realization.representation (U q) (theta q)).comp (j q)) ≠ 0 →
        Representation.IsIrreducible
          (representation chi.down.val.realization.representation (U q) (theta q))) ∧
      SelectorAutomorphismGeometryR2.InnerProduct
        (SelectorStabilizerGeometryR2.automorphisms chi.down.val)
        (SelectorStabilizerGeometryR2.lowerAutomorphisms chi.down.val (U p) (theta p)) ∧
      ∃ beta : Irr (SelectorStabilizerGeometryR2.originalLower (U p) (theta p)),
        (∀ m, beta m = (SourceSelectorCoverR2.betaRepresentation
          chi.down.val.realization.representation (U p) (theta p)).character m) ∧
        characterInnerProduct (beta : SelectorStabilizerGeometryR2.originalLower (U p) (theta p) → ℂ)
          (fun m => chi.down.val m.val) = 1 ∧
        (∀ m : SelectorStabilizerGeometryR2.originalLower (U p) (theta p),
          beta m = (Nat.card (U p) : ℂ)⁻¹ * ∑ u : U p,
            theta p u⁻¹ * chi.down.val (m.val * u)) ∧
        ((theta p).field ≤ beta.field ∧ beta.field ≤ chi.down.val.field ⊔ (theta p).field) ∧
        beta.field = chi.down.val.field ⊔ (theta p).field ∧
        ∃ P : CyclotomicMatchedPairRealization N chi.down.val.realization
            (automorphisms chi.down.val),
          ∃ e : originalLower (U p) (theta p) ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (e m) = beta m) := by
  have hall := OddDOriginalPrescribedActorR57.original_prescribed_actor
    N rho U B theta j p0 F phi hphi a hlabel hconj
    Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
    B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
    himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit
    jReg FHReg FTReg zReg omegaReg hzReg hzzReg hwReg hwzReg hwordsReg
    hHzReg hHwReg hTzReg hTwReg hLangHReg hLangTReg modelReg hNReg x
    FCount ZCount hZCount KCount z0Count volumeCount deltaCount hdeltaEvenCount
    hFCount hcommCount i hi q hqReg hcoord hfixedCount iCCount hmodelCount hcovCount hcentreCount
    volumeHCount hvolumeHCount hZtorusCount kSpinCount hKSpinCount
    c0Count hCount hfaith hbaseCount hvolumeCount T hTReg hfixBase
    kComp gComp graphComp dualComp oddComp cusp staircase hcoordinates hkComp hgComp
    hcusp hstaircase iota FComp semi lineEquiv scalar representative character
    hfixedComp hrepresentative hconjugation hcentralComp hclass hscalarNormalForm
    hscalarInjective hcharacter
    ESep hE hB0 hjReg iCReg hmodelCReg hcovCReg hcentreCReg
    volumeHReg hvolumeHReg hZtorusReg hlift hcoordSep hmapAut hthetaAut hinner hdegree
  obtain ⟨p, hp, horbit, hirr, hactor, beta, hbeta, hpairing, htrace, hfields⟩ := hall chi
  let R := chi.down.val.realization.representation
  letI : Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation R (U p) (theta p)) :=
    (isIrreducible_comp_iff_of_surjective _
      (SourceSelectorCoverR2.stabilizerEquivOriginal (U p) (theta p)).symm.toMonoidHom
      (SourceSelectorCoverR2.stabilizerEquivOriginal (U p) (theta p)).symm.surjective).mpr
        (hirr p hp)
  have hchi (n : N) : R.character n = chi.down.val n :=
    congrFun chi.down.val.realization_character n
  have hbetagraded : beta = GradedSelectorCharacterR2.beta R (U p) (theta p) := by
    apply Irr.ext
    intro m
    exact (hbeta m).trans (GradedSelectorCharacterR2.beta_apply R (U p) (theta p) m).symm
  have hAbove : Irr.LiesAbove (originalLower (U p) (theta p)).subtype beta chi.down.val := by
    change characterInnerProduct (beta : originalLower (U p) (theta p) → ℂ)
      (fun m => chi.down.val m.val) ≠ 0
    rw [hpairing]
    exact one_ne_zero
  let anchor : Subgroup.center N → cyclotomicClosure := fun z =>
    (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z : cyclotomicClosure)
  let atAnchor : Subgroup.center N → originalLower (U p) (theta p) := fun z =>
    (centerPoint (U p) (theta p) z).val
  have hAnchor : ∀ z, beta.closureValue (atAnchor z) =
      (beta.degree : cyclotomicClosure) * anchor z :=
    central_anchor (U p) (theta p) chi.down.val beta hAbove
  let packet : Set (Irr N) := {psi | Irr.LiesAbove N.subtype psi rho}
  have hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ u, sigma ((theta p).closureValue u) = (theta p).closureValue u) →
      (∀ z, sigma (anchor z) = anchor z) →
      Irr.galoisConjugate hN sigma chi.down.val ∈ packet := by
    intro sigma _ hkappa
    obtain ⟨nu, hnu, htwist⟩ := hTwist sigma hkappa
    exact (OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist
      chi.down.val).mpr chi.down.property
  let fB : B p →* originalLower (U p) (theta p) :=
    (SourceSelectorCoverR2.stabilizerEquivOriginal (U p) (theta p)).toMonoidHom.comp (j p)
  have hseparate : ∀ psi ∈ packet,
      (∀ b : fB.range,
        OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) psi b.val.val =
          OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) chi.down.val b.val.val) →
      psi = chi.down.val := by
    intro psi hpsi hvalues
    apply OddDOriginalProjectorPacketSeparationR57.original_projector_separation
      N rho U B theta j p0 F phi hphi a hlabel hconj
      Z hZ z0 hz0 hz02 volume delta hdeltaEven hdelta hF hcommVolume hLang
      B0 z lambda hscalar hcomm hpair d hindex c0 hnegative h hbase hvolume htotal
      himage hJbase eU eB hU hJ htheta hB hfix hbaseOrbit chi p (hdegree p) hp psi hpsi
    intro b
    exact hvalues ⟨fB b, ⟨b, rfl⟩⟩
  have hformula : ∀ m : originalLower (U p) (theta p), beta.closureValue m =
      OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) chi.down.val m.val := by
    rw [hbetagraded]
    exact OddDOriginalProjectorSeparationR54.graded_closure_formula
      (U p) (theta p) chi.down.val R hchi (hdegree p)
  have hreverse : chi.down.val.field ≤ beta.field :=
    OddDOriginalProjectorSeparationR54.original_field_le
      (U p) (theta p) chi.down.val beta hN hfields.1 hformula
      anchor atAnchor hAnchor packet hpacket fB.range hseparate
  have heq : beta.field = chi.down.val.field ⊔ (theta p).field :=
    le_antisymm hfields.2 (sup_le hreverse hfields.1)
  have hgraded : chi.down.val.field ≤ (GradedSelectorCharacterR2.beta R (U p) (theta p)).field := by
    rw [← hbetagraded]
    exact hreverse
  obtain ⟨P, e, he, halpha⟩ := ArbitraryGradedSelectorR52.matched_selector
    chi.down.val R hchi (U p) (theta p) (hdegree p) hactor (hproper p hp)
    hgraded hOmega (hLower p hp)
  refine ⟨p, hp, horbit, hirr, hactor, beta, hbeta, hpairing, htrace, hfields,
    heq, P, e, he, ?_⟩
  intro m
  exact (halpha m).trans (congrArg (fun eta : Irr (originalLower (U p) (theta p)) => eta m)
    hbetagraded.symm)

end Feit.OddDOriginalBetaAnchorMatchedR57
