import Feit.OddDOriginalY1SelectedACSeparationR67
import Feit.OddDOriginalY0PacketFourR66
import Feit.OddDOriginalY0DiagonalPacketR66
import Feit.OddDOriginalDiagonalAmbientR57

/-! Original y=1 Case A packet and literal diagonal fibres. The SAME
Taylor-supported class and GIVEN chi produce xi and g internally. Saturation
of the actual restriction-projector sum derives coefficient one and vanishing
of every other occurring projector, without a dimension premise for those
competitors. The precise tau0 component/Jordan dictionary and actual regular
embedding boundary then derive packet cardinality and its literal fibres.
The original pair atlas, automorphism covariance and final actor remain
separate. No packet count, free action, inertia or positive-orbit conclusion
is an input. No Case B or y0 public application is used. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1CaseAPacketFibresR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3

open SourceSelectorCoverR2

local macro "cachedProjectorDimensionSum" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1SelectedACSeparationR67
    `Feit.OddDOriginalY1SelectedACSeparationR67.actual_projector_dimension_sum)).raw⟩

local macro "cachedPacketCountFromCoefficients" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0PacketFourR66
    `Feit.OddDOriginalY0PacketFourR66.packet_card_eq_selftwists_of_coefficients)).raw⟩

local macro "cachedActualQuotientFactor" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0DiagonalPacketR66
    `Feit.OddDOriginalY0DiagonalPacketR66.factor_actual_quotient)).raw⟩

/-- Subordinate scalar-sum step for the actual A projector. The competing
projector needs only positivity; no competing dimension-D input is used. -/
private theorem selected_projector_saturates_restriction
    {G N : Type} [Group G] [Group N] [Finite G] [Finite N]
    (i : N →* G) (rho : Irr G) (U : Subgroup N) (theta : Irr U)
    (D : ℕ) (hD : 0 < D)
    (htotal : Module.finrank ℂ (space (rho.realization.representation.comp i) U theta) = D)
    (xi : Irr N) (hxi : Irr.LiesAbove i xi rho)
    (hxiD : Module.finrank ℂ (space xi.realization.representation U theta) = D) :
    characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ i) = 1 ∧
    ∀ tau : Irr N, Irr.LiesAbove i tau rho → tau ≠ xi →
      Module.finrank ℂ (space tau.realization.representation U theta) = 0 := by
  classical
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp i)
  let m (eta : Irr N) : ℤ := Module.finrank ℂ (space eta.realization.representation U theta)
  have hv (eta : Irr N) : 0 ≤ v eta := OrdinaryVirtualExpansionR2.coefficient_nonnegative _ eta
  have hm (eta : Irr N) : 0 ≤ m eta := Int.natCast_nonneg _
  have hvpair (eta : Irr N) : (v eta : ℂ) =
      characterInnerProduct (eta : N → ℂ) ((rho : G → ℂ) ∘ i) := by
    have h := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp i) eta
    change (v eta : ℂ) = characterInnerProduct (eta : N → ℂ)
      (rho.realization.character ∘ i) at h
    rwa [Irr.realization_character] at h
  have hnonzero (eta : Irr N) (heta : Irr.LiesAbove i eta rho) : v eta ≠ 0 := by
    intro hz
    apply heta
    rw [← hvpair, hz, Int.cast_zero]
  have hxine := hnonzero xi hxi
  have hxipos : 1 ≤ v xi := by have := hv xi; omega
  have hxid : m xi = (D : ℤ) := by dsimp [m]; rw [hxiD]
  have hDz : (0 : ℤ) < D := by exact_mod_cast hD
  have hs := cachedProjectorDimensionSum i rho U theta
  rw [htotal] at hs
  change ∑ eta ∈ v.support, v eta * m eta = (D : ℤ) at hs
  have hsubxi : ({xi} : Finset (Irr N)) ⊆ v.support := by
    intro eta heta
    have he : eta = xi := Finset.mem_singleton.mp heta
    subst eta
    exact Finsupp.mem_support_iff.mpr hxine
  have hsingle := Finset.sum_le_sum_of_subset_of_nonneg hsubxi
    (fun eta _ _ => mul_nonneg (hv eta) (hm eta))
  rw [Finset.sum_singleton, hs, hxid] at hsingle
  have hxiOne : v xi = 1 := by
    apply le_antisymm ?_ hxipos
    by_contra hnot
    have htwo : (2 : ℤ) ≤ v xi := by omega
    have hbound := mul_le_mul_of_nonneg_right htwo (le_of_lt hDz)
    linarith
  constructor
  · rw [← hvpair xi, hxiOne, Int.cast_one]
  · intro tau htau hneq
    have htaune := hnonzero tau htau
    have htaupos : 1 ≤ v tau := by have := hv tau; omega
    by_contra hnzero
    have htaud : 0 < m tau := by
      dsimp only [m]
      exact_mod_cast (Nat.pos_of_ne_zero hnzero)
    have hsub : ({xi, tau} : Finset (Irr N)) ⊆ v.support := by
      intro eta heta
      simp only [Finset.mem_insert, Finset.mem_singleton] at heta
      rcases heta with rfl | rfl
      · exact Finsupp.mem_support_iff.mpr hxine
      · exact Finsupp.mem_support_iff.mpr htaune
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun eta _ _ => mul_nonneg (hv eta) (hm eta))
    have hpair : ∑ eta ∈ ({xi, tau} : Finset (Irr N)), v eta * m eta =
        v xi * m xi + v tau * m tau := by simp [Ne.symm hneq]
    rw [hpair, hs, hxid, hxiOne, one_mul] at hsum
    have hterm : 0 < v tau * m tau :=
      mul_pos (lt_of_lt_of_le (by decide : (0 : ℤ) < 1) htaupos) htaud
    linarith

private theorem restriction_coefficients_from_selected
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (rho : Irr G) (xi : Irr N) (hxi : Irr.LiesAbove N.subtype xi rho)
    (hxiOne : characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1)
    (tau : Irr N) (htau : Irr.LiesAbove N.subtype tau rho) :
    characterInnerProduct (tau : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 := by
  obtain ⟨a, ha⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho xi tau hxi htau
  rw [← ha]
  exact (OrdinaryCliffordOrbitR3.pairing_conjugate N rho xi a).trans hxiOne

private theorem volume_scalar_fixed
    {H A : Type} [Group H] [Group A] {s : ℕ}
    (zH : Subgroup.center H) (minusOne : Subgroup.center A)
    (volumeH : (Fin (2*s) → ZMod 2) → H) (cliff : H →* A)
    (generator : Fin (2*s) → A) (FH : H →* H) (FA : A →* A)
    (delta : Fin (2*s) → ZMod 2)
    (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
      zH minusOne volumeH cliff generator FH FA delta) : FH (zH : H) = zH := by
  apply hVolume.faithful
  calc
    cliff (FH (zH : H)) = FA (cliff (zH : H)) := (hVolume.F_compat zH).symm
    _ = FA (minusOne : A) := congrArg FA hVolume.scalar
    _ = (minusOne : A) := hVolume.F_scalar
    _ = cliff (zH : H) := hVolume.scalar.symm

private theorem centre_torus_fixed
    {H T : Type} [Group H] [CommGroup T]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (z : Subgroup.center H) (hz : FH (z : H) = z) : FT (j z) = j z := by
  have he : FZ z = z := Subtype.ext ((hFZ z).symm.trans hz)
  exact (hjF z).trans (congrArg j he)

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s) →* Ac c)
  (Fc : ∀ c, Ac c →* Ac c)
  (hc : ∀ c, OriginalComponentInput (pc c) (Fc c))
  (c0 : O) (Drho : ℚ[X]) (Gamma : O → G → ℂ) (Y : O → ℂ)

local instance : Fintype O := Fintype.ofFinite O

variable
  (hTaylor : characterInnerProduct
    (fun g => ∑ c : O, (((Fc c).eqLocus (MonoidHom.id (Ac c))).index : ℂ) *
      star (Y c) * Gamma c g) rho =
        (Nat.card (Ac c0) : ℂ) / (Drho.trailingCoeff.den : ℂ))
  (hY : ∀ c, Y c = 1)
  (U : O → Subgroup G) (theta : ∀ c, Irr (U c))
  (ell : ∀ c, U c →* ℂˣ) (hTheta : ∀ c u, theta c u = (ell c u : ℂ))
  (opp : O ≃ O)
  (hGGGR : ∀ c, Gamma (opp c) = inducedCharacterFunction (U c) (theta c))

include hr hc hTaylor hY hTheta hGGGR in
theorem original_same_selected_case_A_packet_fibres (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
  let selected := OddDOriginalY1CaseBSaturationR66.supportedClass
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
    (hOG := hOG) (hOH := hOH) (hJordan := hJordan);
  let Uin : Subgroup N := (U selected.val).subgroupOf N;
  let thetaN : Irr Uin := thetaInSubgroup N (U selected.val) (hUN selected.val)
    (theta selected.val);
  ∀ {H T : Type} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)
  (Ubar : Subgroup H)
  (hU : (Subgroup.subgroupOf (U selected.val) N) = (originalU FH Ubar).map (spinIntoN j FH FT FZ hFZ hjF N model hN))
  (Pbar EH : Subgroup H) (hEP : EH ≤ Pbar)
  [hRadicalNormal : (Ubar.subgroupOf Pbar).Normal]
  {S Fq K : Type*} [Fintype S] [DecidableEq S]
  [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra.IsAlgebraic Fq K]
  (lengths : S → ℕ) (coeff : S → Fq)
  (hcoeff : ∀ v, coeff v ≠ 0) (hodd : ∀ v, Odd (lengths v))
  (piK : H →* (ChainMatrix (F := K) lengths)ˣ)
  (piF : fixedSpin FH →* (ChainMatrix (F := Fq) lengths)ˣ)
  (rootCount : ℕ) (x : Fin rootCount → K → H)
  (y : Fin rootCount → K → (ChainMatrix (F := K) lengths)ˣ)
  (scale : Fin rootCount → K)
  (hroot : OriginalRootInput lengths coeff hcoeff hodd FH Pbar Ubar piK piF rootCount x y scale)
  (hj : Function.Injective j)
  (p : ℕ) [Fact p.Prime] [CharP Fq p] [Algebra (ZMod p) Fq]
  (psi : AddChar (ZMod p) ℂ) (htwo : (2 : Fq) ≠ 0)
  (Xmatrix : ChainMatrix (F := Fq) lengths)
  (hcentral : ∀ b ∈ EH,
    (piK b).val * Xmatrix.map (algebraMap Fq K) * ((piK b)⁻¹).val =
      Xmatrix.map (algebraMap Fq K))
  (hformula : ∀ u : originalU FH Ubar,
    (thetaInSubgroup N (U selected.val) (hUN selected.val) (theta selected.val)) (baseRadicalMap j FH FT FZ hFZ hjF N model hN (Subgroup.subgroupOf (U selected.val) N) Ubar hU u) =
      psi (Algebra.trace (ZMod p) Fq (Matrix.trace
        (Xmatrix * cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (piF u.val).val))))
  {A : Type} [Group A]
  (zH : Subgroup.center H) (minusOne : Subgroup.center A)
  (volumeH : (Fin (2*s) → ZMod 2) → H)
  (cliff : H →* A) (generator : Fin (2*s) → A)
  (FA : A →* A) (delta : Fin (2*s) → ZMod 2)
  (hVolume : OddDOriginalVolumeRelationsR59.OriginalVolumeInput
    zH minusOne volumeH cliff generator FH FA delta)
  (hSigned : OriginalSignedInput zH EH volumeH)
  (hzH : zH*zH=1) (hz : (zH : H) ≠ 1)
  (hnegative : (scalarCharacter zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned
    j FT FZ hFZ hjF model rho
    (scalarGenerator zH minusOne volumeH cliff generator FH FA delta hVolume EH hSigned) : ℂ) = -1)
  (caseSign : ZMod 2) (hCase : delta = fun _ => caseSign)
  [hAbelian : IsMulCommutative (G ⧸ N)]
  {AComp OL JL ZD Ddual : Type} [Group AComp] [Group ZD] [Group Ddual]
  [MulAction AComp (OL × OL × JL)]
  (kComp gComp : AComp) (graphComp : OL → OL) (dualComp : JL → JL) (oddComp : Bool)
  (cusp : OL) (staircase : JL)
  (hcoordinates : Function.Bijective (OddDOriginalComponentTwistsR55.componentWord kComp gComp))
  (hkComp : ∀ (u v : OL) (t : JL), kComp • (u,v,t) = (graphComp u,graphComp v,t))
  (hgComp : ∀ (u v : OL) (t : JL), gComp • (u,v,t) =
    (if oddComp then graphComp v else v,u,dualComp t))
  (hcusp : graphComp cusp = cusp) (hstaircase : dualComp staircase = staircase)
  (iota : ZD →* Ddual) (Fdual : MulAut Ddual) (sDual : Ddual)
  (lineEquiv : ZD ≃* (G ⧸ N →* ℂˣ))
  (scalar : AComp →* ZD) (representative : AComp → Ddual)
  (character : Ddual → (OL × OL × JL) → Irr G)
  (hfixedComp : ∀ a, Fdual (representative a) = representative a)
  (hrepresentative : ∀ a,
    representative a * sDual * (representative a)⁻¹ = iota (scalar a) * sDual)
  (hconjugation : ∀ a, Fdual (representative a) = representative a → ∀ label,
    character (representative a * sDual * (representative a)⁻¹) (a • label) =
      character sDual label)
  (hcentralComp : ∀ z label g,
    character (iota z * sDual) label g =
      (lineEquiv z (QuotientGroup.mk' N g) : ℂ) * character sDual label g)
  (hclass : ∀ z label,
    (character sDual label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)) =
      character sDual label → ∃ u : Ddual, u * (iota z * sDual) * u⁻¹ = sDual)
  (hscalarNormalForm : ∀ z : ZD,
    (∃ u : Ddual, u * (iota z * sDual) * u⁻¹ = sDual) → ∃ a : AComp, scalar a = z)
  (hscalar : Function.Injective scalar)
  (hRho : rho = character sDual (cusp,cusp,staircase))
  (omegaReg : Subgroup.center H) (hwReg : omegaReg ≠ 1) (hwzReg : omegaReg ≠ zH)
  (hwordsReg : Function.Surjective (OddDOriginalDiagonalQuotientR57.centreWord zH omegaReg))
  (hHwReg : FH (omegaReg : H) = omegaReg)
  (hLangH : ∀ h : H, ∃ a : H, FH a * a⁻¹ = h)
  (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t),
  let hHzReg := volume_scalar_fixed zH minusOne volumeH cliff generator FH FA delta hVolume;
  let hfReg := OddDOriginalDiagonalQuotientR57.diagonal_fixed j FH FT zH omegaReg
    hwordsReg hHzReg hHwReg
    (centre_torus_fixed j FH FT FZ hFZ hjF zH hHzReg)
    (centre_torus_fixed j FH FT FZ hFZ hjF omegaReg hHwReg);
  let q : G →* OddDOriginalDiagonalQuotientR57.diagonalKernel j :=
    (OddDOriginalDiagonalQuotientR57.boundary j FH FT hfReg).comp model.toMonoidHom;
  let T0 : Subgroup G := (OddDOriginalDiagonalQuotientR57.torusImage j FH FT hfReg).comap
    model.toMonoidHom;
  ∃ xi : Irr N, ∃ g : G,
  ∃ e : OddDOriginalDiagonalQuotientR57.diagonalKernel j ≃ OrdinaryCyclicPacketSumR6.Packet N rho,
    Irr.LiesAbove N.subtype xi rho ∧ Irr.LiesAbove Uin.subtype thetaN xi ∧
    Irr.automorphism (MulAut.conjNormal g) xi = chi ∧
    characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 ∧
    (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
      characterInnerProduct (tau : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1) ∧
    Module.finrank ℂ (space xi.realization.representation Uin thetaN) = 2^(s-1) ∧
    Module.finrank ℂ (space (rho.realization.representation.comp N.subtype) Uin thetaN) = 2^(s-1) ∧
    (∀ c : O, c ≠ selected.val →
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 0) ∧
    (∀ tau : Irr N, Irr.LiesAbove N.subtype tau rho →
      (0 < Module.finrank ℂ (space tau.realization.representation Uin thetaN) ↔ tau = xi)) ∧
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) = 4 ∧
    Function.Surjective q ∧ q.ker = N ⊔ T0 ∧ T0 ≤ Subgroup.center G ∧
    (∀ a : G, (e (q a)).val = Irr.automorphism (MulAut.conjNormal a) xi) ∧
    (∀ a b : G, Irr.automorphism (MulAut.conjNormal a) xi =
      Irr.automorphism (MulAut.conjNormal b) xi ↔ q a = q b) ∧
    (e (q g)).val = chi := by
  intro selected Uin thetaN
  intro H T _ _ j FH FT FZ hFZ hjF model hN
  intro Ubar hU Pbar EH hEP hRadicalNormal S Fq K _ _ _
  intro _ _ _ _ lengths coeff hcoeff hodd piK piF rootCount x
  intro y scale hroot hj p _ _ _ psi htwo Xmatrix hcentral
  intro hformula A _ zH minusOne volumeH cliff generator FA delta hVolume hSigned
  intro hzH hz hnegative caseSign hCase hAbelian
  intro AComp OL JL ZD Ddual _ _ _ _ kComp gComp graphComp dualComp oddComp
  intro cusp staircase hcoordinates hkComp hgComp hcusp hstaircase
  intro iota Fdual sDual lineEquiv scalar representative character hfixedComp
  intro hrepresentative hconjugation hcentralComp hclass hscalarNormalForm hscalar hRho
  intro omegaReg hwReg hwzReg hwordsReg hHwReg hLangH hLangT
  intro hHzReg hfReg q T0
  obtain ⟨xi, g0, hxi, htheta, hgxi, hpos, eM, hval, htrace, hdim⟩ :=
    OddDOriginalY1SelectedProjectorTransportR67.original_y1_same_selected_full_projector_transport
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
  have hsourcePositive : 0 < Module.finrank ℂ (space xi.realization.representation Uin thetaN) := by
    rw [hdim]
    exact hpos
  obtain ⟨hxiD, _, hrhoD, hzero⟩ :=
    OddDOriginalY1ACProjectorR66.case_A_y1_projector_saturated
      (rho := rho) (O := O) (representative := r) (hrepresentative := hr) (s := s)
      (Ac := Ac) (pc := pc) (Fc := Fc) (hc := hc) (baseClass := c0)
      (Drho := Drho) (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (UG := U) (thetaG := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
      (hGGGR := hGGGR) (N := N) (hUN := hUN) (chosen := selected.val) (j := j)
      (FH := FH) (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
      (model := model) (hN := hN) (Ubar := Ubar) (hU := hU) (Pbar := Pbar)
      (EH := EH) (hEP := hEP) (lengths := lengths) (coeff := coeff) (hcoeff := hcoeff)
      (hodd := hodd) (piK := piK) (piF := piF) (rootCount := rootCount) (x := x)
      (y := y) (scale := scale) (hroot := hroot) (hj := hj) (p := p)
      (psi := psi) (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
      (zH := zH) (minusOne := minusOne) (volumeH := volumeH) (cliff := cliff) (generator := generator)
      (FA := FA) (delta := delta) (hVolume := hVolume) (hSigned := hSigned) (chi := xi)
      (hAbove := hxi) (hzH := hzH) (hz := hz) (hnegative := hnegative) (hpos := hsourcePositive)
      (hs := hs) (hCusp := hCusp) (hHook := hHook) (hg := hg) (hh := hh)
      (hOG := hOG) (hOH := hOH) (hJordan := hJordan) caseSign hCase
  have hrhoN : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      Uin thetaN) = 2^(s-1) :=
    (finrank_space_eq rho.realization.representation N (U selected.val)
      (hUN selected.val) (theta selected.val)).trans hrhoD
  have hD : 0 < 2^(s-1) := pow_pos (by decide : 0 < (2 : ℕ)) _
  obtain ⟨hxiOne, hother⟩ := selected_projector_saturates_restriction
    N.subtype rho Uin thetaN (2^(s-1)) hD hrhoN xi hxi hxiD
  have hcoeff (tau : Irr N) (htau : Irr.LiesAbove N.subtype tau rho) :
      characterInnerProduct (tau : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 :=
    restriction_coefficients_from_selected N rho xi hxi hxiOne tau htau
  have hpacket : Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) = 4 := by
    calc
      _ = Nat.card {ell : G ⧸ N →* ℂˣ //
          rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} :=
        cachedPacketCountFromCoefficients N rho hcoeff
      _ = 4 := by
        rw [hRho]
        exact OddDOriginalComponentTwistsR55.original_self_twists_card
          kComp gComp graphComp dualComp oddComp cusp staircase hcoordinates
          hkComp hgComp hcusp hstaircase N iota Fdual sDual lineEquiv scalar
          representative character hfixedComp hrepresentative hconjugation
          hcentralComp hclass hscalarNormalForm hscalar
  have hzReg : zH ≠ 1 := by
    intro he
    apply hz
    exact congrArg Subtype.val he
  have hN0 : N = (OddDOriginalDiagonalQuotientR57.spinImage j FH FT hfReg).comap
      model.toMonoidHom := by
    exact hN
  have hdata : Function.Surjective q ∧ q.ker = N ⊔ T0 ∧
      T0 ≤ Subgroup.center G ∧ Nat.card (OddDOriginalDiagonalQuotientR57.diagonalKernel j) = 4 :=
    OddDOriginalDiagonalAmbientR57.original_ambient_data j FH FT zH omegaReg
      hzReg hzH hwReg hwzReg hwordsReg hHzReg hHwReg
      (centre_torus_fixed j FH FT FZ hFZ hjF zH hHzReg)
      (centre_torus_fixed j FH FT FZ hFZ hjF omegaReg hHwReg)
      hLangH hLangT model N T0 hN0 rfl
  obtain ⟨hq, hker, hT, hcardD⟩ := hdata
  let xiPacket : OrdinaryCyclicPacketSumR6.Packet N rho := ⟨xi,hxi⟩
  obtain ⟨e, he⟩ := cachedActualQuotientFactor N T0 rho xiPacket q hq hker hT
    (hcardD.trans hpacket.symm)
  have heval (a : G) : (e (q a)).val = Irr.automorphism (MulAut.conjNormal a) xi := by
    exact congrArg Subtype.val (he a)
  have hfibre (a b : G) : Irr.automorphism (MulAut.conjNormal a) xi =
      Irr.automorphism (MulAut.conjNormal b) xi ↔ q a = q b := by
    constructor
    · intro hab
      apply e.injective
      apply Subtype.ext
      exact (heval a).trans (hab.trans (heval b).symm)
    · intro hab
      exact (heval a).symm.trans ((congrArg (fun d => (e d).val) hab).trans (heval b))
  have hinc (tau : Irr N) (htau : Irr.LiesAbove N.subtype tau rho) :
      0 < Module.finrank ℂ (space tau.realization.representation Uin thetaN) ↔ tau = xi := by
    constructor
    · intro hp
      by_contra hn
      rw [hother tau htau hn] at hp
      exact (Nat.lt_irrefl 0) hp
    · intro heq
      subst tau
      rw [hxiD]
      exact hD
  exact ⟨xi,g0,e,hxi,htheta,hgxi,hxiOne,hcoeff,hxiD,hrhoN,hzero,hinc,
    hpacket,hq,hker,hT,heval,hfibre,(heval g0).trans hgxi⟩

end Feit.OddDOriginalY1CaseAPacketFibresR67
