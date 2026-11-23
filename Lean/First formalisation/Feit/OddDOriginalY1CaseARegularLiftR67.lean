import Feit.OddDOriginalY1CaseALiteralPairOrbitsR67

/-! SAME original Case A rational regular lift. All original inputs and the
nineteen accepted selected-character/pair-orbit conclusions are retained.
The existing torus Lang law corrects the central Frobenius defect of an
adjoint-fixed representative in the literal antidiagonal quotient. No extra
Lang premise, rational Spin-to-SO surjectivity, or pair covariance is assumed.
Prime/graph Spin naturality and actual generator covariance remain separate. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators commutatorElement
open Polynomial
namespace Feit.OddDOriginalY1CaseARegularLiftR67
open SelectorStabilizerGeometryR2 IsotypicStabilizerTraceR2
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalProperR58
open OddDOriginalFixedVolumeCentreR59 OddDOriginalFixedVolumeProjectorR59
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59
open OddDOriginalSubgroupProjectorTransportR65 CenteredJordanSumR2
open OddDOriginalOrthogonalOddChainsR58 AllCharacteristicCayleyR2 FiniteFieldFixedMatricesR3
open SourceSelectorCoverR2 OddDOriginalY0GivenPairLineR66
open OddDOriginalY0PairAssignmentR66 OddDOriginalY0CommonClassR66
open OrdinarySelectedPairInertiaR6

local macro "cachedVolumeScalarFixed" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseAPacketFibresR67
    `Feit.OddDOriginalY1CaseAPacketFibresR67.volume_scalar_fixed)).raw⟩

local macro "cachedCentreTorusFixed" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseAPacketFibresR67
    `Feit.OddDOriginalY1CaseAPacketFibresR67.centre_torus_fixed)).raw⟩

private theorem regular_lift_of_adjoint_fixed
    {H T G : Type*} [Group H] [CommGroup T] [Group G]
    (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
    (FZ : Subgroup.center H →* Subgroup.center H)
    (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
    (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))
    (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)))
    (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t)
    (v : H) (hv : QuotientGroup.mk' (Subgroup.center H) (FH v) =
      QuotientGroup.mk' (Subgroup.center H) v) :
    ∃ (a : G) (t : T), (model a).val =
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t) := by
  have hz : FH v * v⁻¹ ∈ Subgroup.center H := by
    simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp hv)
  let z : Subgroup.center H := ⟨FH v * v⁻¹,hz⟩
  obtain ⟨t,ht⟩ := hLangT (j z)⁻¹
  have hmem : (FH v,FT t) / (v,t) ∈
      OddDOriginalDiagonalQuotientR57.diagonalKernel j := by
    refine ⟨z,?_⟩
    apply Prod.ext
    · change FH v * v⁻¹ = FH v / v
      exact (div_eq_mul_inv (FH v) v).symm
    · change (j z)⁻¹ = FT t / t
      simpa only [div_eq_mul_inv] using ht.symm
  have hfixed : quotientFrobenius j FH FT FZ hFZ hjF
      (QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t)) =
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t) := by
    change QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (FH v,FT t) =
      QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t)
    exact QuotientGroup.eq_iff_div_mem.mpr hmem
  let fixed : (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ OddDOriginalDiagonalQuotientR57.diagonalKernel j)) :=
    ⟨QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t),hfixed⟩
  refine ⟨model.symm fixed,t,?_⟩
  exact congrArg Subtype.val (model.apply_symm_apply fixed)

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
theorem original_same_selected_case_A_regular_lift (hs : 2 ≤ s)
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
  let hHzReg := cachedVolumeScalarFixed zH minusOne volumeH cliff generator FH FA delta hVolume;
  let hfReg := OddDOriginalDiagonalQuotientR57.diagonal_fixed j FH FT zH omegaReg
    hwordsReg hHzReg hHwReg
    (cachedCentreTorusFixed j FH FT FZ hFZ hjF zH hHzReg)
    (cachedCentreTorusFixed j FH FT FZ hFZ hjF omegaReg hHwReg);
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
    (e (q g)).val = chi ∧
    (∀ (a : G) (tau : Irr N), Irr.LiesAbove N.subtype tau rho →
      (0 < Module.finrank ℂ (space tau.realization.representation
        (Uin.map (MulAut.conjNormal a).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal a) Uin thetaN)) ↔
          tau = Irr.automorphism (MulAut.conjNormal a) xi)) ∧
    (∀ a b : G, q a = q b ↔
      ∃ n : N, ((n : G) * b)⁻¹ * a ∈
        OrdinarySelectedPairInertiaR6.ambientPairStabilizer N Uin thetaN) ∧
    (∀ (d : O) (a : G),
      0 < Module.finrank ℂ (space chi.realization.representation
        (((U d).subgroupOf N).map (MulAut.conjNormal a).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal a) ((U d).subgroupOf N)
          (thetaInSubgroup N (U d) (hUN d) (theta d)))) →
      d = selected.val ∧ ∃ n : N, ((n : G) * g)⁻¹ * a ∈
        OrdinarySelectedPairInertiaR6.ambientPairStabilizer N Uin thetaN) ∧
    (∀ v : H, QuotientGroup.mk' (Subgroup.center H) (FH v) =
        QuotientGroup.mk' (Subgroup.center H) v →
      ∃ (a : G) (t : T), (model a).val =
        QuotientGroup.mk' (OddDOriginalDiagonalQuotientR57.diagonalKernel j) (v,t)) := by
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
  obtain ⟨xi,g0,e,hxi,htheta,hgxi,hxiOne,hcoeffOne,hxiD,hrhoD,hzero,hinc,
      hpacket,hq,hker,hT,heval,hfibre,heGiven,htransport,horbit,hcanonical⟩ :=
    OddDOriginalY1CaseALiteralPairOrbitsR67.original_same_selected_case_A_literal_pair_orbits
      (rho := rho) (O := O) (r := r) (hr := hr)
      (s := s) (Ac := Ac) (pc := pc) (Fc := Fc)
      (hc := hc) (c0 := c0) (Drho := Drho) (Gamma := Gamma)
      (Y := Y) (hTaylor := hTaylor) (hY := hY) (U := U)
      (theta := theta) (ell := ell) (hTheta := hTheta) (opp := opp)
      (hGGGR := hGGGR) (hs := hs) (Dcusp := Dcusp) (DA := DA)
      (OG := OG) (OH := OH) (Ocusp := Ocusp) (g := g)
      (h := h) (c := c) (num := num) (den := den)
      (a := a) (hCusp := hCusp) (hHook := hHook) (hg := hg)
      (hh := hh) (hOG := hOG) (hOH := hOH) (hJordan := hJordan)
      (N := N) (hUN := hUN) (chi := chi) (hchi := hchi)
      (H := H) (T := T) (j := j) (FH := FH)
      (FT := FT) (FZ := FZ) (hFZ := hFZ) (hjF := hjF)
      (model := model) (hN := hN) (Ubar := Ubar) (hU := hU)
      (Pbar := Pbar) (EH := EH) (hEP := hEP) (S := S)
      (Fq := Fq) (K := K) (lengths := lengths) (coeff := coeff)
      (hcoeff := hcoeff) (hodd := hodd) (piK := piK) (piF := piF)
      (rootCount := rootCount) (x := x) (y := y) (scale := scale)
      (hroot := hroot) (hj := hj) (p := p) (psi := psi)
      (htwo := htwo) (Xmatrix := Xmatrix) (hcentral := hcentral) (hformula := hformula)
      (A := A) (zH := zH) (minusOne := minusOne) (volumeH := volumeH)
      (cliff := cliff) (generator := generator) (FA := FA) (delta := delta)
      (hVolume := hVolume) (hSigned := hSigned) (hzH := hzH) (hz := hz)
      (hnegative := hnegative) (caseSign := caseSign) (hCase := hCase) (AComp := AComp)
      (OL := OL) (JL := JL) (ZD := ZD) (Ddual := Ddual)
      (kComp := kComp) (gComp := gComp) (graphComp := graphComp) (dualComp := dualComp)
      (oddComp := oddComp) (cusp := cusp) (staircase := staircase) (hcoordinates := hcoordinates)
      (hkComp := hkComp) (hgComp := hgComp) (hcusp := hcusp) (hstaircase := hstaircase)
      (iota := iota) (Fdual := Fdual) (sDual := sDual) (lineEquiv := lineEquiv)
      (scalar := scalar) (representative := representative) (character := character) (hfixedComp := hfixedComp)
      (hrepresentative := hrepresentative) (hconjugation := hconjugation) (hcentralComp := hcentralComp) (hclass := hclass)
      (hscalarNormalForm := hscalarNormalForm) (hscalar := hscalar) (hRho := hRho) (omegaReg := omegaReg)
      (hwReg := hwReg) (hwzReg := hwzReg) (hwordsReg := hwordsReg) (hHwReg := hHwReg)
      (hLangH := hLangH) (hLangT := hLangT)
  exact ⟨xi,g0,e,hxi,htheta,hgxi,hxiOne,hcoeffOne,hxiD,hrhoD,hzero,hinc,
    hpacket,hq,hker,hT,heval,hfibre,heGiven,htransport,horbit,hcanonical,
    regular_lift_of_adjoint_fixed j FH FT FZ hFZ hjF model hLangT⟩

end Feit.OddDOriginalY1CaseARegularLiftR67
