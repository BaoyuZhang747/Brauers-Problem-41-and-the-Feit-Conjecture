import Feit.OddDOriginalCountBoundaryCaseBR57
import Feit.OddDOriginalPairActorR54
import Feit.ArbitraryGradedSelectorR52

/-! Original case-B graded character on the SAME contributing projector.
The proved unique N-orbit and literal automorphism transport give the full
prescribed actor product. The original full-stabilizer representation gives
the SAME beta, its multiplicity one, weighted trace and two field bounds.
Reverse field inclusion and the matched-pair conclusion are separate.
Original regular-embedding, refined geometry, Clifford/Taylor and component
applicability remain explicit. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalPrescribedActorR57
open IsotypicStabilizerTraceR2 OddDOriginalEnrichedIndicesR55
open OddDOriginalLiteralIncidenceR55 OddDOriginalRationalSwapR54


private noncomputable instance subgroupFintype {A : Type} [Group A] [Finite A]
    (U : Subgroup A) : Fintype U := Fintype.ofFinite U

private theorem projected_identity_pairing {A H : Type} [Group A] [Finite A] [Group H]
    (chi : Irr A) (U : Subgroup A) (eta : Irr U)
    (j : H →* stabilizer U eta) (hdegree : eta.degree = 1) :
    Representation.character ((representation chi.realization.representation U eta).comp j) 1 =
      characterInnerProduct (eta : U → ℂ) (fun u => chi u.val) := by
  have hchi (n : A) : chi.realization.representation.character n = chi n :=
    congrFun chi.realization_character n
  change (representation chi.realization.representation U eta).character (j 1) = _
  rw [map_one, GradedIsotypicTraceR2.character_formula
    chi.realization.representation U eta hdegree]
  simp only [map_one, one_mul, hchi, characterInnerProduct, mul_comm]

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
/-- The original full actor and graded character conclusions for each literal constituent. -/
theorem original_prescribed_actor [IsMulCommutative (G ⧸ N)]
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
    (hdegree : ∀ p : Pair, (theta p).degree = 1) :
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
        ((theta p).field ≤ beta.field ∧ beta.field ≤ chi.down.val.field ⊔ (theta p).field) := by
  have hall := OddDOriginalCountBoundaryCaseBR57.original_count_boundary_case_B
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
    volumeHReg hvolumeHReg hZtorusReg hlift hcoordSep

  intro chi
  obtain ⟨p, hp, horbit, hirr⟩ := hall chi
  let R := chi.down.val.realization.representation
  letI : Representation.IsIrreducible (representation R (U p) (theta p)) := hirr p hp
  letI : Nontrivial (representation R (U p) (theta p)).asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (stabilizer (U p) (theta p))) _
  letI : Nontrivial (space R (U p) (theta p)) :=
    (representation R (U p) (theta p)).asModuleEquiv.symm.nontrivial
  have hbasePair : characterInnerProduct (theta p : U p → ℂ)
      (fun u => chi.down.val u.val) ≠ 0 := by
    rw [← projected_identity_pairing chi.down.val (U p) (theta p) (j p) (hdegree p),
      Representation.char_one]
    exact Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hunique : ∀ q : Pair,
      characterInnerProduct (theta q : U q → ℂ) (fun u => chi.down.val u.val) ≠ 0 →
        ∃ n : N, (MulAut.conj n) • p = q := by
    intro q hq
    have hnonzero : Representation.character
        ((representation R (U q) (theta q)).comp (j q)) ≠ 0 := by
      intro he
      have he1 := congrFun he 1
      have hh := projected_identity_pairing chi.down.val (U q) (theta q) (j q) (hdegree q)
      exact hq (hh.symm.trans he1)
    obtain ⟨n, hn⟩ := (horbit q).mp hnonzero
    exact ⟨n, (hinner n p).trans hn⟩
  have hactor := OddDOriginalPairActorR54.full_innerProduct
    U hmapAut theta hthetaAut chi.down.val p hbasePair hunique
  letI : Representation.IsIrreducible
      (SourceSelectorCoverR2.betaRepresentation R (U p) (theta p)) :=
    (isIrreducible_comp_iff_of_surjective _
      (SourceSelectorCoverR2.stabilizerEquivOriginal (U p) (theta p)).symm.toMonoidHom
      (SourceSelectorCoverR2.stabilizerEquivOriginal (U p) (theta p)).symm.surjective).mpr
        (hirr p hp)
  letI : Representation.IsIrreducible R := chi.down.val.realization.irreducible
  letI : Nontrivial R.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) _
  letI : Nontrivial (Fin chi.down.val.realization.dimension → ℂ) :=
    R.asModuleEquiv.symm.nontrivial
  let beta := GradedSelectorCharacterR2.beta R (U p) (theta p)
  refine ⟨p, hp, horbit, hirr, hactor, beta, ?_, ?_⟩
  · exact GradedSelectorCharacterR2.beta_apply R (U p) (theta p)
  · exact ArbitraryGradedSelectorR52.character_conclusions chi.down.val R
      (fun n => congrFun chi.down.val.realization_character n) (U p) (theta p) (hdegree p)

end Feit.OddDOriginalPrescribedActorR57
