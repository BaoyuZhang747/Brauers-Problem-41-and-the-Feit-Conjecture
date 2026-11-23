import Feit.OddDOriginalSpinCanonicalBetaR58
import Feit.OddDOriginalCliffordExponentR58
import Feit.OddDOriginalProjectorSmallFieldR54
import Feit.CharacterExponent
import Feit.OrdinaryVirtualExpansionR2

/-! The original Case-B small-field bound on the SAME selected beta.
The primitive actual Clifford/finite-centre dictionaries derive fourth powers
on the existing B family and central character values. The genuine restricted
beta representation has integral character expansion, hence CF4 values there.
The existing same-packet projector separation gives the upper character field
bound. One retained SpinCanonicalBeta call supplies the same p/beta/matched
realization; no field, exponent, theta-normalization or twist outcome is input.
The original rational block/root/regular/canonical/Brauer interpretation and
separate exact source registrations remain explicit. This is Case B only. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
namespace Feit.OddDOriginalSpinSmallFieldR58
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

private theorem representation_values_four {A V : Type} [Group A] [Finite A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : Representation ℂ A V) (hfour : ∀ a : A, a ^ 4 = 1) (a : A) :
    R.character a ∈ cyclotomicField 4 := by
  let v := OrdinaryVirtualExpansionR2.character R
  have hv := congrFun (OrdinaryVirtualExpansionR2.character_values R) a
  rw [← hv]
  change v.sum (fun chi n => (n : ℂ) * chi a) ∈ cyclotomicField 4
  apply IntermediateField.sum_mem
  intro chi _
  apply IntermediateField.mul_mem _ (IntermediateField.intCast_mem _ _)
  have he : Monoid.exponent A ∣ 4 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one hfour
  have hc := chi.realization.field_le_cyclotomic_exponent.trans
    (cyclotomicField_le_of_dvd he)
  apply hc
  rw [Irr.realization_field]
  exact mem_characterField (chi : A → ℂ) a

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
/-- Add the original CFp-sup-CF4 upper bounds to the SAME selected Case-B
character and matched realization, using actual primitive Clifford inputs. -/
theorem original_spin_small_field_matched [IsMulCommutative (G ⧸ N)]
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
    {sp_S sp_F sp_K : Type*} [Fintype sp_S] [DecidableEq sp_S]
    [Field sp_F] [Finite sp_F] [Field sp_K] [Algebra sp_F sp_K]
    [Algebra.IsAlgebraic sp_F sp_K]
    (sp_lengths : sp_S → ℕ) (sp_a : sp_S → sp_F)
    (sp_ha : ∀ s, sp_a s ≠ 0) (sp_hodd : ∀ s, Odd (sp_lengths s))
    (sp_Pbar sp_Ubar : Subgroup HReg)
    (sp_piK : HReg →* (OddDOriginalOrthogonalOddChainsR58.ChainMatrix (F := sp_K) sp_lengths)ˣ)
    (sp_piF : OddDOriginalSpinRadicalThetaR58.fixedSpin FHReg →*
      (OddDOriginalOrthogonalOddChainsR58.ChainMatrix (F := sp_F) sp_lengths)ˣ)
    (sp_r : ℕ) (sp_x : Fin sp_r → sp_K → HReg)
    (sp_y : Fin sp_r → sp_K → (OddDOriginalOrthogonalOddChainsR58.ChainMatrix (F := sp_K) sp_lengths)ˣ)
    (sp_c : Fin sp_r → sp_K)
    (sp_hroot : OddDOriginalSpinRadicalThetaR58.OriginalRootInput sp_lengths sp_a
      sp_ha sp_hodd FHReg sp_Pbar sp_Ubar sp_piK sp_piF sp_r sp_x sp_y sp_c)
    (sp_p : ℕ) [Fact sp_p.Prime] [CharP sp_F sp_p] [Algebra (ZMod sp_p) sp_F]
    (sp_psi : AddChar (ZMod sp_p) ℂ) (sp_hpsi : sp_psi ≠ 1)
    (sp_htwo : (2 : sp_F) ≠ 0) (sp_n : ℕ) (sp_hn : 5 ≤ sp_n)
    (sp_hdim : ∑ s, sp_lengths s = 2 * sp_n)
    (sp_hmult : ∀ d, (Finset.univ.filter (fun s => sp_lengths s = d)).card ≤ 2)
    [Group.IsPerfect N] [IsSimpleGroup (N ⧸ Subgroup.center N)]
    (sp_hcentre : OddDOriginalSpinRadicalProperR58.OriginalFiniteCentreInput sp_p FHReg)
    (sp_hUbase : U p0 = (OddDOriginalSpinRadicalThetaR58.originalU FHReg sp_Ubar).map
      (OddDOriginalSpinFamilyR58.spinIntoN jReg FHReg FTReg (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg) N modelReg hNReg))
    (sp_X : OddDOriginalOrthogonalOddChainsR58.ChainMatrix (F := sp_F) sp_lengths)
    (sp_hX : sp_X = CenteredJordanSumR2.shiftOperator sp_lengths sp_F)
    (sp_hformula : ∀ u : OddDOriginalSpinRadicalThetaR58.originalU FHReg sp_Ubar,
      theta p0 (OddDOriginalSpinFamilyR58.baseRadicalMap jReg FHReg FTReg (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg)
        N modelReg hNReg U p0 sp_Ubar sp_hUbase u) =
        sp_psi (Algebra.trace (ZMod sp_p) sp_F (Matrix.trace
          (sp_X * AllCharacteristicCayleyR2.cayley (2 : sp_F)⁻¹ (2 : sp_F)⁻¹
            (sp_piF u.val).val))))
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
    (chi : Packet N rho)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    {ct_D ct_A : Type*} [Group ct_D] [Group ct_A]
    (ct_z0 ct_omega : Subgroup.center N) (ct_hz02 : ct_z0 ^ 2 = 1) (ct_hz0ne : ct_z0 ≠ 1)
    (ct_F : ct_D →* ct_D) (ct_s : ct_D) (ct_hFs : ct_F ct_s = ct_s)
    (ct_p : Subgroup.centralizer ({ct_s} : Set ct_D) →* ct_A)
    (ct_hLang : ∀ d : ct_p.ker, ∃ correction : ct_p.ker,
      ((correction : Subgroup.centralizer ({ct_s} : Set ct_D)) : ct_D)⁻¹ *
          ct_F ((correction : Subgroup.centralizer ({ct_s} : Set ct_D)) : ct_D) =
        ((d : Subgroup.centralizer ({ct_s} : Set ct_D)) : ct_D))
    (ct_k : ct_A) (ct_g ct_reflection : ct_D) (ct_c ct_u : ℕ) (ct_y ct_tau : Bool)
    (ct_hk2 : ct_k ^ 2 = 1)
    (ct_hinverts : 0 < ct_c → ct_reflection * ct_s * ct_reflection⁻¹ = ct_s⁻¹)
    (ct_hgcentral : Commute ct_g ct_s)
    (ct_hcomponentR : ∀ d : Subgroup.centralizer ({ct_s} : Set ct_D),
      (d : ct_D) = ct_F ct_reflection * ct_reflection⁻¹ → ct_p d = ct_k ^ (ct_c * ct_y.toNat))
    (ct_hcomponentGR : ∀ d : Subgroup.centralizer ({ct_s} : Set ct_D),
      (d : ct_D) = ct_F (ct_g * ct_reflection) * (ct_g * ct_reflection)⁻¹ →
        ct_p d = ct_k ^ (ct_tau.toNat + ct_c * ct_y.toNat))
    (ct_hs4 : ct_s ^ 4 = 1) (ct_hs2 : ct_c = 0 → ct_s ^ 2 = 1)
    (ct_hcharge : ct_tau = false → (chi.down.val.realization.centralCharacter ct_omega : ℂ) =
      (-1) ^ ct_u * Complex.I ^ (ct_c * ct_y.toNat))
    {ct_Dtilde : Type*} [Group ct_Dtilde]
    (ct_Ftilde : ct_Dtilde →* ct_Dtilde) (ct_q : ct_Dtilde →* ct_D)
    (ct_hfixedLift : ∀ h : ct_D, ct_F h = h →
      ∃ hTilde : ct_Dtilde, ct_Ftilde hTilde = hTilde ∧ ct_q hTilde = h)
    (ct_hkernelCentral : ∀ z : ct_Dtilde, ct_q z = 1 → ∀ t : ct_Dtilde, Commute z t)
    (ct_sTilde : ct_Dtilde) (ct_hqs : ct_q ct_sTilde = ct_s) (ct_hFsTilde : ct_Ftilde ct_sTilde = ct_sTilde)
    (ct_R : Subgroup ct_Dtilde) [Finite ct_R] (ct_hR : ∀ x, x ∈ ct_R ↔ ct_Ftilde x = x)
    (ct_hcommon : Monoid.exponent ct_R = Monoid.exponent G)
    (ct_T : Subgroup ct_Dtilde) (ct_hsT : ct_sTilde ∈ ct_T) (ct_hkernelT : ct_q.ker ≤ ct_T)
    (ct_isMaxSplit : Subgroup ct_Dtilde → Prop) (ct_hT : ct_isMaxSplit ct_T)
    (ct_hTtransport : ∀ h : ct_Dtilde, h ∈ ct_R →
      (Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde) →
      ct_isMaxSplit (ct_T.map (MulAut.conj h).toMonoidHom))
    (ct_hGM : ∀ T1 T2 : Subgroup ct_Dtilde, ct_isMaxSplit T1 → ct_isMaxSplit T2 →
      ∃ cR : ct_Dtilde, cR ∈ ct_R ∧ cR ∈ Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {ct_O ct_J ct_HO ct_HJ : Type*} [Group ct_HO] [Group ct_HJ] [Finite ct_HJ]
    (ct_orthogonal : ct_O → Irr ct_HO) (ct_typeA : ct_J → Irr ct_HJ)
    (ct_hOrthogonal : Function.Injective ct_orthogonal) (ct_hTypeA : Function.Injective ct_typeA)
    (ct_graph : ct_O → ct_O) (ct_graphGroup : MulAut ct_HO)
    (ct_hGraph : ∀ v x, ct_orthogonal (ct_graph v) x = ct_orthogonal v (ct_graphGroup x))
    (ct_dual : ct_J → ct_J) (ct_hDual : ∀ j x, ct_typeA (ct_dual j) x = ct_typeA j x⁻¹)
    (ct_cusp : ct_O) (ct_staircase : ct_J)
    (ct_hCuspGraph : ∀ x, ct_orthogonal ct_cusp (ct_graphGroup x) = ct_orthogonal ct_cusp x)
    (ct_hCuspRat : ∀ x, ∃ a : ℚ, ct_orthogonal ct_cusp x = (a : ℂ))
    (ct_hStaircaseRat : ∀ x, ∃ a : ℚ, ct_typeA ct_staircase x = (a : ℂ))
    (ct_coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → ct_O → ct_O)
    (ct_coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → ct_J → ct_J)
    (ct_coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → ct_O × ct_O × ct_J → ct_O × ct_O × ct_J)
    (ct_hCoefficientO : ∀ t v x, ct_orthogonal (ct_coefficientO t v) x = t (ct_orthogonal v x))
    (ct_hCoefficientJ : ∀ t j x, ct_typeA (ct_coefficientJ t j) x = t (ct_typeA j x))
    (ct_hCoefficientTuple : ∀ t (v w : ct_O) (j : ct_J),
      ct_coefficientTuple t (v, w, j) = (ct_coefficientO t v, ct_coefficientO t w, ct_coefficientJ t j))
    (ct_transport : ct_Dtilde → ct_O × ct_O × ct_J → ct_O × ct_O × ct_J)
    (ct_hTransport : ∀ n : ct_Dtilde, n ∈ ct_R → n ∈ Subgroup.normalizer (ct_T : Set ct_Dtilde) →
      (Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : ct_O × ct_O × ct_J,
        ct_transport n t =
          (if leftGraph then ct_graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then ct_graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then ct_dual t.2.2 else t.2.2))
    (ct_lineEquiv : ↥(ct_q.ker ⊓ ct_R) ≃* (G ⧸ N →* ℂˣ))
    (ct_character : ct_Dtilde → ct_O × ct_O × ct_J → Irr G)
    (ct_hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (ct_hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (ct_character ct_sTilde label) =
        ct_character (ct_sTilde ^ r) (ct_coefficientTuple tau0 label))
    (ct_hConjugation : ∀ t v n : ct_Dtilde,
      t ∈ ct_T → v ∈ ct_T → t ∈ ct_R → v ∈ ct_R → n ∈ ct_R →
      n ∈ Subgroup.normalizer (ct_T : Set ct_Dtilde) →
      Subgroup.centralizer ({t} : Set ct_Dtilde) = Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde) →
      Subgroup.centralizer ({v} : Set ct_Dtilde) = Subgroup.centralizer ({ct_sTilde} : Set ct_Dtilde) →
      n * t * n⁻¹ = v → ∀ label, ct_character v (ct_transport n label) = ct_character t label)
    (ct_hCentral : ∀ z : ↥(ct_q.ker ⊓ ct_R), ∀ label,
      ct_character (ct_sTilde * z) label =
        (ct_character ct_sTilde label).twist ((ct_lineEquiv z).comp (QuotientGroup.mk' N)))
    (ct_hrho : rho = ct_character ct_sTilde (ct_cusp, ct_cusp, ct_staircase))
    {cl_A : Type} [Group cl_A]
    (cl_cliff : HReg →* cl_A) (cl_minusOne : Subgroup.center cl_A)
    (cl_lengths : Fin (2*s) → ℕ) (cl_generator : Fin (2*s) → cl_A)
    (cl_hClifford : OddDOriginalCliffordExponentR58.OriginalCliffordInput
      zReg z0 ESep volume volumeHReg cl_cliff cl_minusOne cl_lengths cl_generator)
    (cl_hFixedCentre : OddDOriginalCliffordExponentR58.OriginalFixedCentreInput FHReg)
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
        (cyclotomicField sp_p ≤ beta.field ∧ beta.field ≤ chi.down.val.field ⊔ cyclotomicField sp_p) ∧
        beta.field = chi.down.val.field ⊔ cyclotomicField sp_p ∧
        chi.down.val.field ≤ cyclotomicField sp_p ⊔ cyclotomicField 4 ∧
        beta.field ≤ cyclotomicField sp_p ⊔ cyclotomicField 4 ∧
        ∃ P : CyclotomicMatchedPairRealization N chi.down.val.realization
            (automorphisms chi.down.val),
          ∃ e : originalLower (U p) (theta p) ≃* (P.normal ⊓ P.lower : Subgroup P.ambient),
            (∀ m, P.normalEquiv ⟨(e m).val, (e m).property.1⟩ = m.val) ∧
            (∀ m, P.pair.alpha.character (e m) = beta m) := by
  have hfamily := OddDOriginalSpinFamilyR58.original_family_properties
    (j := jReg) (FH := FHReg) (FT := FTReg) (hf := (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg))
    (N := N) (model := modelReg) (hN := hNReg)
    (U := U) (p0 := p0) (Ubar := sp_Ubar) (hUbase := sp_hUbase)
    (lengths := sp_lengths) (a := sp_a) (ha := sp_ha) (hodd := sp_hodd)
    (Pbar := sp_Pbar) (piK := sp_piK) (piF := sp_piF)
    (r := sp_r) (x := sp_x) (y := sp_y) (c := sp_c) (hroot := sp_hroot)
    (p := sp_p) (psi := sp_psi) (hpsi := sp_hpsi) (htwo := sp_htwo)
    (n := sp_n) (hn := sp_hn) (hdim := sp_hdim) (hmult := sp_hmult)
    (hj := hjReg) (hcentre := sp_hcentre) (theta := theta)
    (Xmatrix := sp_X) (hX := sp_hX) (hformula := sp_hformula)
    (eU := eU) (hU := hU) (htheta := htheta) (hbaseOrbit := hbaseOrbit)
  have hdegree : ∀ p : Pair, (theta p).degree = 1 := fun p => (hfamily p).1
  have hfield : ∀ p : Pair, (theta p).field = cyclotomicField sp_p :=
    fun p => (hfamily p).2.1
  have hfour := OddDOriginalCliffordExponentR58.original_B_four
    (N := N) (B := B) (p0 := p0) (F := F) (phi := phi) (B0 := B0)
    (z0 := z0) (E := ESep) (volume := volume) (jH := jReg) (zH := zReg)
    (hzH := hzzReg) (iC := iCReg) (hcentre := hcentreCReg)
    (volumeH := volumeHReg) (hvolume := hvolumeHReg)
    (cliff := cl_cliff) (minusOne := cl_minusOne)
    (lengths := cl_lengths) (generator := cl_generator) (hClifford := cl_hClifford)
    (hB0 := hB0) (himage := himage) (FH := FHReg) (FT := FTReg) (hf := (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg))
    (model := modelReg) (hmodel := hmodelCReg) (eB := eB) (hbaseOrbit := hbaseOrbit)
  have hcentral := OddDOriginalCliffordExponentR58.original_central_values
    jReg FHReg FTReg (OddDOriginalDiagonalQuotientR57.diagonal_fixed jReg FHReg FTReg zReg omegaReg
        hwordsReg hHzReg hHwReg hTzReg hTwReg) N modelReg hNReg hjReg cl_hFixedCentre
    zReg omegaReg hzReg hzzReg hwReg hwzReg hwordsReg chi.down.val
  have hTwist : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : Subgroup.center N,
        sigma (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z :
          cyclotomicClosure) =
          (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z :
            cyclotomicClosure)) →
        ∃ nu : G →* ℂˣ, (∀ n : N, nu n = 1) ∧
          Irr.galoisConjugate hG sigma rho = rho.twist nu :=
    OddDOriginalCentralCharacterTwistsR57.original_central_character_twists
      (G := G) (D := ct_D) (A := ct_A)
      (N := N) (chi := chi.down.val) (z0 := ct_z0)
      (omega := ct_omega) (hz02 := ct_hz02) (hz0ne := ct_hz0ne)
      (F := ct_F) (s := ct_s) (hFs := ct_hFs)
      (p := ct_p) (hLang := ct_hLang) (k := ct_k)
      (g := ct_g) (reflection := ct_reflection) (c := ct_c)
      (u := ct_u) (y := ct_y) (tau := ct_tau)
      (hk2 := ct_hk2) (hinverts := ct_hinverts) (hgcentral := ct_hgcentral)
      (hcomponentR := ct_hcomponentR) (hcomponentGR := ct_hcomponentGR) (hs4 := ct_hs4)
      (hs2 := ct_hs2) (hcharge := ct_hcharge) (Dtilde := ct_Dtilde)
      (Ftilde := ct_Ftilde) (q := ct_q) (hfixedLift := ct_hfixedLift)
      (hkernelCentral := ct_hkernelCentral) (sTilde := ct_sTilde) (hqs := ct_hqs)
      (hFsTilde := ct_hFsTilde) (R := ct_R) (hR := ct_hR)
      (hcommon := ct_hcommon) (T := ct_T) (hsT := ct_hsT)
      (hkernelT := ct_hkernelT) (isMaxSplit := ct_isMaxSplit) (hT := ct_hT)
      (hTtransport := ct_hTtransport) (hGM := ct_hGM) (O := ct_O)
      (J := ct_J) (HO := ct_HO) (HJ := ct_HJ)
      (orthogonal := ct_orthogonal) (typeA := ct_typeA) (hOrthogonal := ct_hOrthogonal)
      (hTypeA := ct_hTypeA) (graph := ct_graph) (graphGroup := ct_graphGroup)
      (hGraph := ct_hGraph) (dual := ct_dual) (hDual := ct_hDual)
      (cusp := ct_cusp) (staircase := ct_staircase) (hCuspGraph := ct_hCuspGraph)
      (hCuspRat := ct_hCuspRat) (hStaircaseRat := ct_hStaircaseRat) (coefficientO := ct_coefficientO)
      (coefficientJ := ct_coefficientJ) (coefficientTuple := ct_coefficientTuple) (hCoefficientO := ct_hCoefficientO)
      (hCoefficientJ := ct_hCoefficientJ) (hCoefficientTuple := ct_hCoefficientTuple) (transport := ct_transport)
      (hTransport := ct_hTransport) (lineEquiv := ct_lineEquiv) (character := ct_character)
      (hG := hG) (hN := hN) (hcomplex := ct_hcomplex)
      (hSV := ct_hSV) (hConjugation := ct_hConjugation) (hCentral := ct_hCentral)
      (rho := rho) (hrho := ct_hrho)
  have hmain := OddDOriginalSpinCanonicalBetaR58.original_spin_canonical_beta_matched
    (G := G) (Pair := Pair) (C := C)
    (Z0 := Z0) (s := s) (N := N)
    (rho := rho) (U := U) (B := B)
    (theta := theta) (j := j) (p0 := p0)
    (F := F) (phi := phi) (hphi := hphi)
    (a := a) (hlabel := hlabel) (hconj := hconj)
    (Z := Z) (hZ := hZ) (z0 := z0)
    (hz0 := hz0) (hz02 := hz02) (volume := volume)
    (delta := delta) (hdeltaEven := hdeltaEven) (hdelta := hdelta)
    (hF := hF) (hcommVolume := hcommVolume) (hLang := hLang)
    (B0 := B0) (z := z) (lambda := lambda)
    (hscalar := hscalar) (hcomm := hcomm) (hpair := hpair)
    (d := d) (hindex := hindex) (c0 := c0)
    (hnegative := hnegative) (h := h) (hbase := hbase)
    (hvolume := hvolume) (htotal := htotal) (himage := himage)
    (hJbase := hJbase) (eU := eU) (eB := eB)
    (hU := hU) (hJ := hJ) (htheta := htheta)
    (hB := hB) (hfix := hfix) (hbaseOrbit := hbaseOrbit)
    (HReg := HReg) (TReg := TReg) (jReg := jReg)
    (FHReg := FHReg) (FTReg := FTReg) (zReg := zReg)
    (omegaReg := omegaReg) (hzReg := hzReg) (hzzReg := hzzReg)
    (hwReg := hwReg) (hwzReg := hwzReg) (hwordsReg := hwordsReg)
    (hHzReg := hHzReg) (hHwReg := hHwReg) (hTzReg := hTzReg)
    (hTwReg := hTwReg) (hLangHReg := hLangHReg) (hLangTReg := hLangTReg)
    (modelReg := modelReg) (hNReg := hNReg) (x := x)
    (CCount := CCount) (sCount := sCount) (FCount := FCount)
    (ZCount := ZCount) (hZCount := hZCount) (KCount := KCount)
    (z0Count := z0Count) (volumeCount := volumeCount) (deltaCount := deltaCount)
    (hdeltaEvenCount := hdeltaEvenCount) (hFCount := hFCount) (hcommCount := hcommCount)
    (i := i) (hi := hi) (q := q)
    (hqReg := hqReg) (hcoord := hcoord) (hfixedCount := hfixedCount)
    (iCCount := iCCount) (hmodelCount := hmodelCount) (hcovCount := hcovCount)
    (hcentreCount := hcentreCount) (volumeHCount := volumeHCount) (hvolumeHCount := hvolumeHCount)
    (hZtorusCount := hZtorusCount) (kSpinCount := kSpinCount) (hKSpinCount := hKSpinCount)
    (c0Count := c0Count) (hCount := hCount) (hfaith := hfaith)
    (hbaseCount := hbaseCount) (hvolumeCount := hvolumeCount) (T := T)
    (hTReg := hTReg) (hfixBase := hfixBase) (AComp := AComp)
    (OComp := OComp) (JComp := JComp) (ZComp := ZComp)
    (DComp := DComp) (kComp := kComp) (gComp := gComp)
    (graphComp := graphComp) (dualComp := dualComp) (oddComp := oddComp)
    (cusp := cusp) (staircase := staircase) (hcoordinates := hcoordinates)
    (hkComp := hkComp) (hgComp := hgComp) (hcusp := hcusp)
    (hstaircase := hstaircase) (iota := iota) (FComp := FComp)
    (semi := semi) (lineEquiv := lineEquiv) (scalar := scalar)
    (representative := representative) (character := character) (hfixedComp := hfixedComp)
    (hrepresentative := hrepresentative) (hconjugation := hconjugation) (hcentralComp := hcentralComp)
    (hclass := hclass) (hscalarNormalForm := hscalarNormalForm) (hscalarInjective := hscalarInjective)
    (hcharacter := hcharacter) (ESep := ESep) (hE := hE)
    (hB0 := hB0) (hjReg := hjReg) (iCReg := iCReg)
    (hmodelCReg := hmodelCReg) (hcovCReg := hcovCReg) (hcentreCReg := hcentreCReg)
    (volumeHReg := volumeHReg) (hvolumeHReg := hvolumeHReg) (hZtorusReg := hZtorusReg)
    (hlift := hlift) (hcoordSep := hcoordSep) (hmapAut := hmapAut)
    (hthetaAut := hthetaAut) (hinner := hinner) (chi := chi)
    (hG := hG) (hN := hN) (hOmega := hOmega)
    (hLower := hLower) (ct_D := ct_D) (ct_A := ct_A)
    (ct_z0 := ct_z0) (ct_omega := ct_omega) (ct_hz02 := ct_hz02)
    (ct_hz0ne := ct_hz0ne) (ct_F := ct_F) (ct_s := ct_s)
    (ct_hFs := ct_hFs) (ct_p := ct_p) (ct_hLang := ct_hLang)
    (ct_k := ct_k) (ct_g := ct_g) (ct_reflection := ct_reflection)
    (ct_c := ct_c) (ct_u := ct_u) (ct_y := ct_y)
    (ct_tau := ct_tau) (ct_hk2 := ct_hk2) (ct_hinverts := ct_hinverts)
    (ct_hgcentral := ct_hgcentral) (ct_hcomponentR := ct_hcomponentR) (ct_hcomponentGR := ct_hcomponentGR)
    (ct_hs4 := ct_hs4) (ct_hs2 := ct_hs2) (ct_hcharge := ct_hcharge)
    (ct_Dtilde := ct_Dtilde) (ct_Ftilde := ct_Ftilde) (ct_q := ct_q)
    (ct_hfixedLift := ct_hfixedLift) (ct_hkernelCentral := ct_hkernelCentral) (ct_sTilde := ct_sTilde)
    (ct_hqs := ct_hqs) (ct_hFsTilde := ct_hFsTilde) (ct_R := ct_R)
    (ct_hR := ct_hR) (ct_hcommon := ct_hcommon) (ct_T := ct_T)
    (ct_hsT := ct_hsT) (ct_hkernelT := ct_hkernelT) (ct_isMaxSplit := ct_isMaxSplit)
    (ct_hT := ct_hT) (ct_hTtransport := ct_hTtransport) (ct_hGM := ct_hGM)
    (ct_O := ct_O) (ct_J := ct_J) (ct_HO := ct_HO)
    (ct_HJ := ct_HJ) (ct_orthogonal := ct_orthogonal) (ct_typeA := ct_typeA)
    (ct_hOrthogonal := ct_hOrthogonal) (ct_hTypeA := ct_hTypeA) (ct_graph := ct_graph)
    (ct_graphGroup := ct_graphGroup) (ct_hGraph := ct_hGraph) (ct_dual := ct_dual)
    (ct_hDual := ct_hDual) (ct_cusp := ct_cusp) (ct_staircase := ct_staircase)
    (ct_hCuspGraph := ct_hCuspGraph) (ct_hCuspRat := ct_hCuspRat) (ct_hStaircaseRat := ct_hStaircaseRat)
    (ct_coefficientO := ct_coefficientO) (ct_coefficientJ := ct_coefficientJ) (ct_coefficientTuple := ct_coefficientTuple)
    (ct_hCoefficientO := ct_hCoefficientO) (ct_hCoefficientJ := ct_hCoefficientJ) (ct_hCoefficientTuple := ct_hCoefficientTuple)
    (ct_transport := ct_transport) (ct_hTransport := ct_hTransport) (ct_lineEquiv := ct_lineEquiv)
    (ct_character := ct_character) (ct_hcomplex := ct_hcomplex) (ct_hSV := ct_hSV)
    (ct_hConjugation := ct_hConjugation) (ct_hCentral := ct_hCentral) (ct_hrho := ct_hrho)
    (sp_S := sp_S) (sp_F := sp_F) (sp_K := sp_K)
    (sp_lengths := sp_lengths) (sp_a := sp_a) (sp_ha := sp_ha)
    (sp_hodd := sp_hodd) (sp_Pbar := sp_Pbar) (sp_Ubar := sp_Ubar)
    (sp_piK := sp_piK) (sp_piF := sp_piF) (sp_r := sp_r)
    (sp_x := sp_x) (sp_y := sp_y) (sp_c := sp_c)
    (sp_hroot := sp_hroot) (sp_p := sp_p) (sp_psi := sp_psi)
    (sp_hpsi := sp_hpsi) (sp_htwo := sp_htwo) (sp_n := sp_n)
    (sp_hn := sp_hn) (sp_hdim := sp_hdim) (sp_hmult := sp_hmult)
    (sp_hcentre := sp_hcentre) (sp_hUbase := sp_hUbase) (sp_X := sp_X)
    (sp_hX := sp_hX) (sp_hformula := sp_hformula)
  obtain ⟨p, hp, horbit, hirr, hactor, beta, hbeta, hpairing, htrace,
    hfields, heq, hmatched⟩ := hmain
  let anchor : Subgroup.center N → cyclotomicClosure := fun z =>
    (LinearCharacterGalois.closure chi.down.val.realization.centralCharacter z : cyclotomicClosure)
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
  have hformula (m : originalLower (U p) (theta p)) : beta.closureValue m =
      OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p) chi.down.val m.val := by
    have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
      map_natCast cyclotomicClosure.subtype k
    apply Subtype.ext
    simpa only [OddDOriginalProjectorSeparationR54.projectorValue,
      IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_sum,
      hnat, Irr.closureValue_coe] using htrace m
  let K : IntermediateField ℚ ℂ := cyclotomicField sp_p ⊔ cyclotomicField 4
  letI : NeZero sp_p := ⟨(Fact.out : sp_p.Prime).ne_zero⟩
  have hK : K ≤ cyclotomicClosure := sup_le
    (cyclotomicField_le_closure (Fact.out : sp_p.Prime).pos)
    (cyclotomicField_le_closure (by decide : 0 < 4))
  have hthetaK : (theta p).field ≤ K := by rw [hfield]; exact le_sup_left
  have hanchorK (z : Subgroup.center N) : (anchor z : ℂ) ∈ K := by
    apply (show cyclotomicField 4 ≤ K from le_sup_right)
    simpa only [anchor, LinearCharacterGalois.closure_coe] using hcentral z
  have hbetaB (b : B p) : beta (fB b) ∈ cyclotomicField 4 := by
    have hv := representation_values_four (beta.realization.representation.comp fB) (hfour p) b
    change beta.realization.character (fB b) ∈ cyclotomicField 4 at hv
    simpa only [Irr.realization_character] using hv
  have hvaluesK (b : fB.range) :
      (OddDOriginalProjectorSeparationR54.projectorValue (U p) (theta p)
        chi.down.val b.val.val : ℂ) ∈ K := by
    obtain ⟨a, ha⟩ := b.property
    rw [← hformula]
    rw [Irr.closureValue_coe]
    rw [← ha]
    exact (show cyclotomicField 4 ≤ K from le_sup_right) (hbetaB a)
  have hchiK : chi.down.val.field ≤ K :=
    OddDOriginalProjectorSmallFieldR54.original_field_le_of_finite_values
      (U p) (theta p) chi.down.val hN anchor packet hpacket fB.range hseparate
      K hK hthetaK hanchorK hvaluesK
  have hbetaK : beta.field ≤ K := by
    rw [heq]
    exact sup_le hchiK le_sup_left
  exact ⟨p, hp, horbit, hirr, hactor, beta, hbeta, hpairing, htrace,
    hfields, heq, hchiK, hbetaK, hmatched⟩

end Feit.OddDOriginalSpinSmallFieldR58
