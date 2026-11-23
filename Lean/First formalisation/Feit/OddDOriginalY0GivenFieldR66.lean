import Feit.OddDOriginalY0CommonClassR66
import Feit.OddDOriginalCentralCharacterTwistsR57
import Feit.OddDOriginalPrescribedPrimeThetaR58

/-! The GIVEN y=0, tau=0 constituent has values in CFp. The same actual Taylor
class and its actual G-conjugate supply both projector lines. Literal trace
values, actual centre words and evaluated charges supply the field bounds;
canonical character data supply same-rho Galois packet preservation.

The trace formula is the construction in odd_d_graded_data.tex108-110, used
in odd_d_equal_cusps.tex250-251. Centre words and evaluated charges are explicit
original attachment inputs, not a newly registered published result: the
terminal-spin P/Q and pairing calculation remains an original obligation.
No field, line, packet-preservation or separation outcome is an input. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0GivenFieldR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]
local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective
variable (Classes : Set (ConjClasses G))
local instance : Fintype Classes := Fintype.ofFinite Classes

/-- Original y0 upper field bound, with every finite line and packet step derived. -/
theorem original_y0_given_field_le
    {D A : Type*} [Group D] [Group A]
    (N : Subgroup G) [N.Normal] (chi : Irr N)
    (z0 omega : Subgroup.center N) (hz02 : z0 ^ 2 = 1) (hz0ne : z0 ≠ 1)
    (F : D →* D) (sDual : D) (hFs : F sDual = sDual)
    (pDual : Subgroup.centralizer ({sDual} : Set D) →* A)
    (hLang : ∀ d : pDual.ker, ∃ correction : pDual.ker,
      ((correction : Subgroup.centralizer ({sDual} : Set D)) : D)⁻¹ *
          F ((correction : Subgroup.centralizer ({sDual} : Set D)) : D) =
        ((d : Subgroup.centralizer ({sDual} : Set D)) : D))
    (k : A) (gDual reflection : D) (cParam chargeU : ℕ)
    (hk2 : k ^ 2 = 1)
    (hinverts : 0 < cParam → reflection * sDual * reflection⁻¹ = sDual⁻¹)
    (hgcentral : Commute gDual sDual)
    (hcomponentR : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F reflection * reflection⁻¹ → pDual d = 1)
    (hcomponentGR : ∀ d : Subgroup.centralizer ({sDual} : Set D),
      (d : D) = F (gDual * reflection) * (gDual * reflection)⁻¹ →
        pDual d = 1)
    (hs4 : sDual ^ 4 = 1) (hs2 : cParam = 0 → sDual ^ 2 = 1)
    (hCentreWords : ∀ z : Subgroup.center N, ∃ a b : ℕ, z = z0 ^ a * omega ^ b)
    (hchargeZero : (chi.realization.centralCharacter z0 : ℂ) = 1)
    (hchargeOmega : (chi.realization.centralCharacter omega : ℂ) = (-1) ^ chargeU)
    {Dtilde : Type*} [Group Dtilde]
    (Ftilde : Dtilde →* Dtilde) (q : Dtilde →* D)
    (hfixedLift : ∀ h : D, F h = h →
      ∃ hTilde : Dtilde, Ftilde hTilde = hTilde ∧ q hTilde = h)
    (hkernelCentral : ∀ z : Dtilde, q z = 1 → ∀ t : Dtilde, Commute z t)
    (sTilde : Dtilde) (hqs : q sTilde = sDual) (hFsTilde : Ftilde sTilde = sTilde)
    (R : Subgroup Dtilde) [Finite R] (hR : ∀ x, x ∈ R ↔ Ftilde x = x)
    (hcommon : Monoid.exponent R = Monoid.exponent G)
    (T : Subgroup Dtilde) (hsT : sTilde ∈ T) (hkernelT : q.ker ≤ T)
    (isMaxSplit : Subgroup Dtilde → Prop) (hT : isMaxSplit T)
    (hTtransport : ∀ h : Dtilde, h ∈ R →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj h).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      isMaxSplit (T.map (MulAut.conj h).toMonoidHom))
    (hGM : ∀ T1 T2 : Subgroup Dtilde, isMaxSplit T1 → isMaxSplit T2 →
      ∃ cR : Dtilde, cR ∈ R ∧ cR ∈ Subgroup.centralizer ({sTilde} : Set Dtilde) ∧
        T1.map (MulAut.conj cR).toMonoidHom = T2)
    {LabelO LabelJ HO HJ : Type*} [Group HO] [Group HJ] [Finite HJ]
    (orthogonal : LabelO → Irr HO) (typeA : LabelJ → Irr HJ)
    (hOrthogonal : Function.Injective orthogonal) (hTypeA : Function.Injective typeA)
    (graph : LabelO → LabelO) (graphGroup : MulAut HO)
    (hGraph : ∀ v x, orthogonal (graph v) x = orthogonal v (graphGroup x))
    (dual : LabelJ → LabelJ) (hDual : ∀ j x, typeA (dual j) x = typeA j x⁻¹)
    (cusp : LabelO) (staircase : LabelJ)
    (hCuspGraph : ∀ x, orthogonal cusp (graphGroup x) = orthogonal cusp x)
    (hCuspRat : ∀ x, ∃ a : ℚ, orthogonal cusp x = (a : ℂ))
    (hStaircaseRat : ∀ x, ∃ a : ℚ, typeA staircase x = (a : ℂ))
    (coefficientO : (ℂ ≃ₐ[ℚ] ℂ) → LabelO → LabelO)
    (coefficientJ : (ℂ ≃ₐ[ℚ] ℂ) → LabelJ → LabelJ)
    (coefficientTuple : (ℂ ≃ₐ[ℚ] ℂ) → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hCoefficientO : ∀ t v x, orthogonal (coefficientO t v) x = t (orthogonal v x))
    (hCoefficientJ : ∀ t j x, typeA (coefficientJ t j) x = t (typeA j x))
    (hCoefficientTuple : ∀ t (v w : LabelO) (j : LabelJ),
      coefficientTuple t (v, w, j) = (coefficientO t v, coefficientO t w, coefficientJ t j))
    (transport : Dtilde → LabelO × LabelO × LabelJ → LabelO × LabelO × LabelJ)
    (hTransport : ∀ n : Dtilde, n ∈ R → n ∈ Subgroup.normalizer (T : Set Dtilde) →
      (Subgroup.centralizer ({sTilde} : Set Dtilde)).map (MulAut.conj n).toMonoidHom =
        Subgroup.centralizer ({sTilde} : Set Dtilde) →
      ∃ swap leftGraph rightGraph dualFlag : Bool, ∀ t : LabelO × LabelO × LabelJ,
        transport n t =
          (if leftGraph then graph (if swap then t.2.1 else t.1)
            else (if swap then t.2.1 else t.1),
           if rightGraph then graph (if swap then t.1 else t.2.1)
            else (if swap then t.1 else t.2.1),
           if dualFlag then dual t.2.2 else t.2.2))
    (lineEquiv : ↥(q.ker ⊓ R) ≃* (G ⧸ N →* ℂˣ))
    (character : Dtilde → LabelO × LabelO × LabelJ → Irr G)
    (hG : BrauerRealisationInput G) (hN : BrauerRealisationInput N)
    (hcomplex : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ tauCoeff : ℂ ≃ₐ[ℚ] ℂ,
        ∀ z : cyclotomicClosure, (sigma z : ℂ) = tauCoeff (z : ℂ))
    (hSV : ∀ (sigma0 : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (tau0 : ℂ ≃ₐ[ℚ] ℂ) (r : ℕ),
      (∀ z : cyclotomicClosure, (sigma0 z : ℂ) = tau0 (z : ℂ)) →
      Nat.Coprime r (Monoid.exponent G) →
      (∀ z : cyclotomicClosure, z ^ Monoid.exponent G = 1 → sigma0 z = z ^ r) →
      ∀ label, Irr.galoisConjugate hG sigma0 (character sTilde label) =
        character (sTilde ^ r) (coefficientTuple tau0 label))
    (hConjugation : ∀ t v n : Dtilde,
      t ∈ T → v ∈ T → t ∈ R → v ∈ R → n ∈ R →
      n ∈ Subgroup.normalizer (T : Set Dtilde) →
      Subgroup.centralizer ({t} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      Subgroup.centralizer ({v} : Set Dtilde) = Subgroup.centralizer ({sTilde} : Set Dtilde) →
      n * t * n⁻¹ = v → ∀ label, character v (transport n label) = character t label)
    (hCentral : ∀ z : ↥(q.ker ⊓ R), ∀ label,
      character (sTilde * z) label =
        (character sTilde label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)))
    (rho : Irr G) (hrho : rho = character sTilde (cusp, cusp, staircase))
    (rClass : Classes → G) (hr : ∀ cl, ConjClasses.mk (rClass cl) = cl.val)
    (rankS : ℕ) (Ac : Classes → Type) [∀ cl, Group (Ac cl)]
    (pc : ∀ cl, Multiplicative (evenSigns rankS) →* Ac cl)
    (Fc : ∀ cl, Ac cl →* Ac cl)
    (hc : ∀ cl, OriginalComponentInput (pc cl) (Fc cl))
    (c0 : Classes) (Drho : ℚ[X]) (Gamma : Classes → G → ℂ) (Y : Classes → ℂ)
    (hTaylor : characterInnerProduct
      (fun x => ∑ cl : Classes, (((Fc cl).eqLocus (MonoidHom.id (Ac cl))).index : ℂ) *
        star (Y cl) * Gamma cl x) rho =
          (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
    (hY : ∀ cl, Y cl = 1)
    (U : Classes → Subgroup G) (theta : ∀ cl, Irr (U cl))
    (ell : ∀ cl, U cl →* ℂˣ) (hTheta : ∀ cl x, theta cl x = (ell cl x : ℂ))
    (opp : Classes ≃ Classes)
    (hGGGR : ∀ cl, Gamma (opp cl) = inducedCharacterFunction (U cl) (theta cl))
    (hs : 2 ≤ rankS)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {factorsG factorsH c1 c2 num den : List (ℕ × ℚ)} {hookA : ℕ}
    (hCusp1 : OriginalCuspInput rankS 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput rankS 1 D2 O2 c2)
    (hHook : OriginalHookInput DA hookA num den)
    (hg : ValidFactors factorsG) (hh : ValidFactors factorsH)
    (hOG : OG = unitProduct factorsG) (hOH : OH = unitProduct factorsH)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (hUN : ∀ cl, U cl ≤ N) (hchi : Irr.LiesAbove N.subtype chi rho)
    (p : ℕ) [Fact p.Prime]
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    (psi : AddChar (ZMod p) ℂ) (hpsi : psi ≠ 1)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X : Classes → Matrix (Fin dim) (Fin dim) Fq)
    (hTrace : ∀ cl (x : U cl), (ell cl x : ℂ) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val))))) :
    chi.field ≤ cyclotomicField p := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨cl, hRhoLine, _, hGiven⟩ :=
    OddDOriginalY0CommonClassR66.original_y0_common_supported_class
      (rho := rho) (O := Classes) (r := rClass) (hr := hr) (s := rankS)
      (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
  obtain ⟨gPair, hChiLine⟩ := hGiven chi hchi
  let U0 : Subgroup N := (U cl).subgroupOf N
  let theta0 : Irr U0 := thetaInSubgroup N (U cl) (hUN cl) (theta cl)
  let Ug : Subgroup N := U0.map (MulAut.conjNormal gPair).toMonoidHom
  let thetag : Irr Ug := conjugatedTheta (MulAut.conjNormal gPair) U0 theta0
  have hline0 : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U0 theta0) = 1 :=
    (finrank_space_eq rho.realization.representation N (U cl) (hUN cl) (theta cl)).trans hRhoLine
  have hline : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) Ug thetag) = 1 :=
    (OddDOriginalY0CommonClassR66.rho_projector_conjugate_finrank N rho U0 theta0 gPair).trans hline0
  have hpositive : 0 < Module.finrank ℂ (space chi.realization.representation Ug thetag) := by
    change 0 < Module.finrank ℂ (space chi.realization.representation
      (((U cl).subgroupOf N).map (MulAut.conjNormal gPair).toMonoidHom)
      (conjugatedTheta (MulAut.conjNormal gPair) ((U cl).subgroupOf N)
        (thetaInSubgroup N (U cl) (hUN cl) (theta cl))))
    rw [hChiLine]
    exact Nat.zero_lt_one
  have hdegreeCl : (theta cl).degree = 1 := by
    have hOne := hTheta cl 1
    rw [Irr.apply_one, map_one, Units.val_one] at hOne
    exact_mod_cast hOne
  have hdegree : thetag.degree = 1 := by
    change (VirtualFiberProduct.pullbackIrr ((MulAut.conjNormal gPair).subgroupMap U0).symm
      (VirtualFiberProduct.pullbackIrr (Subgroup.subgroupOfEquivOfLe (hUN cl)) (theta cl))).degree = 1
    rw [VirtualFiberProduct.pullbackIrr_degree, VirtualFiberProduct.pullbackIrr_degree, hdegreeCl]
  have hPrime : characterField (fun z : Multiplicative (ZMod p) =>
      (OddDOriginalPrescribedPrimeThetaR58.primeLine p psi z : ℂ)) ≤ cyclotomicField p := by
    simpa only [OddDOriginalPrescribedPrimeThetaR58.primeLine_imageOrder p psi hpsi] using
      linearCharacter_field_le_cyclotomic (OddDOriginalPrescribedPrimeThetaR58.primeLine p psi)
  have hThetaField : (theta cl).field ≤ cyclotomicField p := by
    apply characterField_le_iff.mpr
    intro x
    rw [hTheta, hTrace]
    exact hPrime (mem_characterField _ (Multiplicative.ofAdd
      (Algebra.trace (ZMod p) Fq (Matrix.trace
        (X cl * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹
          ((pi ⟨x.val, hUN cl x.property⟩).val))))))
  have hthetaK : thetag.field ≤ cyclotomicField p := by
    apply characterField_le_iff.mpr
    intro x
    let e0 : U0 ≃* U cl := Subgroup.subgroupOfEquivOfLe (hUN cl)
    let eg : Ug ≃* U0 := ((MulAut.conjNormal gPair).subgroupMap U0).symm
    have heval : thetag x = theta cl (e0 (eg x)) :=
      (VirtualFiberProduct.pullbackIrr_apply eg theta0 x).trans
        (VirtualFiberProduct.pullbackIrr_apply e0 (theta cl) (eg x))
    exact Eq.mpr (congrArg (fun z : ℂ => z ∈ cyclotomicField p) heval)
      (hThetaField (mem_characterField _ _))
  let anchor : Subgroup.center N → cyclotomicClosure := fun z =>
    (LinearCharacterGalois.closure chi.realization.centralCharacter z : cyclotomicClosure)
  have hanchorK : ∀ z, (anchor z : ℂ) ∈ cyclotomicField p := by
    intro z
    change (((LinearCharacterGalois.closure chi.realization.centralCharacter z :
      cyclotomicClosureˣ) : cyclotomicClosure) : ℂ) ∈ cyclotomicField p
    rw [LinearCharacterGalois.closure_coe]
    obtain ⟨a, b, rfl⟩ := hCentreWords z
    rw [map_mul, map_pow, map_pow]
    change (chi.realization.centralCharacter z0 : ℂ) ^ a *
      (chi.realization.centralCharacter omega : ℂ) ^ b ∈ cyclotomicField p
    rw [hchargeZero, hchargeOmega, one_pow, one_mul]
    exact (cyclotomicField p).pow_mem
      ((cyclotomicField p).pow_mem ((cyclotomicField p).neg_mem (cyclotomicField p).one_mem) chargeU) b
  have hpacket : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ x, sigma (thetag.closureValue x) = thetag.closureValue x) →
      (∀ z, sigma (anchor z) = anchor z) →
      Irr.LiesAbove N.subtype (Irr.galoisConjugate hN sigma chi) rho := by
    intro sigma _ hfix
    obtain ⟨nu, hnu, htwist⟩ :=
      OddDOriginalCentralCharacterTwistsR57.original_central_character_twists
        N chi z0 omega hz02 hz0ne F sDual hFs pDual hLang k gDual reflection cParam chargeU
        false false hk2 hinverts hgcentral
        (by simpa only [Bool.toNat_false, Nat.mul_zero, pow_zero] using hcomponentR)
        (by simpa only [Bool.toNat_false, Nat.mul_zero, Nat.zero_add, pow_zero] using hcomponentGR)
        hs4 hs2 (by intro _; simpa only [Bool.toNat_false, Nat.mul_zero, pow_zero, mul_one] using hchargeOmega)
        Ftilde q hfixedLift hkernelCentral sTilde hqs hFsTilde R hR hcommon T hsT hkernelT
        isMaxSplit hT hTtransport hGM orthogonal typeA hOrthogonal hTypeA graph graphGroup
        hGraph dual hDual cusp staircase hCuspGraph hCuspRat hStaircaseRat coefficientO
        coefficientJ coefficientTuple hCoefficientO hCoefficientJ hCoefficientTuple
        transport hTransport lineEquiv character hG hN hcomplex hSV hConjugation hCentral
        rho hrho sigma hfix
    exact (OriginalCentralTwistPacketR57.liesAbove_iff N hG hN sigma rho nu hnu htwist chi).mpr hchi
  exact OddDOriginalProjectorLineR59.original_field_le_of_projector_line
    N.subtype rho Ug thetag chi hchi hdegree hline hpositive hN anchor hpacket
    (cyclotomicField p) (cyclotomicField_le_closure (Fact.out : p.Prime).pos) hthetaK hanchorK

end Feit.OddDOriginalY0GivenFieldR66
