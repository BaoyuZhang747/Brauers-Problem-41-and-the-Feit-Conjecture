import Feit.OddDOriginalY0DiagonalPacketR66
import Feit.OrdinarySelectedPairInertiaR6

/-! The original y=0 literal subgroup-character pairs have exactly the
same fibres modulo N as the actual diagonal boundary. The common class
and base constituent are chosen internally by the accepted projector
assignment. No quotient with a different orbit object is substituted. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0LiteralPairOrbitsR66
open IsotypicStabilizerTraceR2 OrdinaryCyclicPacketSumR6
open OddDOriginalY0PairAssignmentR66 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66 OrdinarySelectedPairInertiaR6
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57

private theorem pair_finrank
    {A : Type} [Group A] [Finite A] (chi : Irr A)
    (U : Subgroup A) (eta : Irr U) (a : MulAut A)
    (ha : a ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta) :
    Module.finrank ℂ (space (Irr.automorphism a chi).realization.representation U eta) =
      Module.finrank ℂ (space chi.realization.representation U eta) := by
  obtain ⟨hU, heta⟩ := (EmbeddedPairAutomorphismsR3.mem_pairStabilizer_iff U eta a).mp ha
  let e : U ≃* U := BKNT.restrictedAutomorphism U ⟨a, hU⟩
  have ht := OddDOriginalProjectedTransportR55.projected_character_transport
    U U eta eta a e (MulEquiv.refl PUnit)
    (1 : PUnit →* stabilizer U eta) (1 : PUnit →* stabilizer U eta)
    (by intro u; rfl)
    (by intro d; exact (map_one a).symm)
    (by intro u; exact heta u)
    chi (Irr.automorphism a chi)
    (by intro n; rw [Irr.automorphism_apply, a.symm_apply_apply]) (1 : PUnit)
  change (representation (Irr.automorphism a chi).realization.representation U eta).character 1 =
    (representation chi.realization.representation U eta).character 1 at ht
  rw [Representation.char_one, Representation.char_one] at ht
  exact_mod_cast ht

private theorem central_mem_pair
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (U : Subgroup N) (eta : Irr U) (t : G) (ht : t ∈ Subgroup.center G) :
    t ∈ ambientPairStabilizer N U eta := by
  have he : MulAut.conjNormal t = (1 : MulAut N) := by
    ext y
    change t * (y : G) * t⁻¹ = y
    calc
      t * (y : G) * t⁻¹ = ((y : G) * t) * t⁻¹ :=
        congrArg (fun z : G => z * t⁻¹) (Subgroup.mem_center_iff.mp ht (y : G)).symm
      _ = y := by simp only [mul_assoc, mul_inv_cancel, mul_one]
  change MulAut.conjNormal t ∈ EmbeddedPairAutomorphismsR3.pairStabilizer U eta
  rw [he]
  exact Subgroup.one_mem _

private theorem literal_orbit_iff
    {G K : Type} [Group G] [Finite G] [Group K]
    (N T0 : Subgroup G) [N.Normal] (rho : Irr G) (xi : Packet N rho)
    (U : Subgroup N) (eta : Irr U) (q : G →* K)
    (hker : q.ker = N ⊔ T0) (hT : T0 ≤ Subgroup.center G)
    (hfibre : ∀ g h, packetConjugate N rho xi g = packetConjugate N rho xi h ↔ q g = q h)
    (hfix : ∀ x ∈ ambientPairStabilizer N U eta,
      Irr.automorphism (MulAut.conjNormal x) xi.val = xi.val)
    (hinner : ∀ (n : N) (g : G),
      packetConjugate N rho xi ((n : G) * g) = packetConjugate N rho xi g)
    (g h : G) :
    packetConjugate N rho xi g = packetConjugate N rho xi h ↔
      ∃ n : N, ((n : G) * h)⁻¹ * g ∈ ambientPairStabilizer N U eta := by
  constructor
  · intro heq
    have hq := (hfibre g h).mp heq
    have hx : g * h⁻¹ ∈ N ⊔ T0 := by
      rw [← hker]
      change q (g * h⁻¹) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    obtain ⟨n, hn, t, ht, hnt⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    have hg : g = (n * h) * t := by
      calc
        g = (g * h⁻¹) * h := by simp only [mul_assoc, inv_mul_cancel, mul_one]
        _ = (n * t) * h := congrArg (fun z : G => z * h) hnt.symm
        _ = n * (t * h) := mul_assoc n t h
        _ = n * (h * t) := congrArg (fun z : G => n * z)
          (Subgroup.mem_center_iff.mp (hT ht) h).symm
        _ = (n * h) * t := (mul_assoc n h t).symm
    refine ⟨⟨n, hn⟩, ?_⟩
    rw [hg]
    simpa only [inv_mul_cancel_left] using
      central_mem_pair N U eta t (hT ht)
  · rintro ⟨n, hn⟩
    let x : G := ((n : G) * h)⁻¹ * g
    have hxfix := hfix x hn
    have hg : g = ((n : G) * h) * x := by
      simp only [x, ← mul_assoc, mul_inv_cancel, one_mul]
    have he : packetConjugate N rho xi g = packetConjugate N rho xi ((n : G) * h) := by
      apply Subtype.ext
      change Irr.automorphism (MulAut.conjNormal g) xi.val =
        Irr.automorphism (MulAut.conjNormal ((n : G) * h)) xi.val
      rw [hg, map_mul, Irr.automorphism_mul, hxfix]
    exact he.trans (hinner n h)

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
/-- Actual pair N-orbits and the diagonal packet have the SAME fibres. -/
theorem original_y0_literal_pair_orbits (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    [IsMulCommutative (G ⧸ N)]
    {A OL JL ZD D : Type} [Group A] [Group ZD] [Group D]
    [MulAction A (OL × OL × JL)]
    (k gComp : A) (graph : OL → OL) (dual : JL → JL) (oddC : Bool)
    (cusp : OL) (staircase : JL)
    (hcoordinates : Function.Bijective (OddDOriginalComponentTwistsR55.componentWord k gComp))
    (hk : ∀ (u v : OL) (t : JL), k • (u, v, t) = (graph u, graph v, t))
    (hgComp : ∀ (u v : OL) (t : JL), gComp • (u, v, t) =
      (if oddC then graph v else v, u, dual t))
    (hcusp : graph cusp = cusp) (hstaircase : dual staircase = staircase)
    (iota : ZD →* D) (F : MulAut D) (sDual : D)
    (lineEquiv : ZD ≃* (G ⧸ N →* ℂˣ))
    (scalar : A →* ZD) (representative : A → D)
    (character : D → (OL × OL × JL) → Irr G)
    (hfixed : ∀ a, F (representative a) = representative a)
    (hrepresentative : ∀ a,
      representative a * sDual * (representative a)⁻¹ = iota (scalar a) * sDual)
    (hconjugation : ∀ a, F (representative a) = representative a → ∀ label,
      character (representative a * sDual * (representative a)⁻¹) (a • label) =
        character sDual label)
    (hcentral : ∀ z label x,
      character (iota z * sDual) label x =
        (lineEquiv z (QuotientGroup.mk' N x) : ℂ) * character sDual label x)
    (hclass : ∀ z label,
      (character sDual label).twist ((lineEquiv z).comp (QuotientGroup.mk' N)) =
        character sDual label → ∃ u : D, u * (iota z * sDual) * u⁻¹ = sDual)
    (hscalarNormalForm : ∀ z : ZD,
      (∃ u : D, u * (iota z * sDual) * u⁻¹ = sDual) → ∃ a : A, scalar a = z)
    (hscalar : Function.Injective scalar)
    (hRho : rho = character sDual (cusp, cusp, staircase))
    {H0 TGeom : Type} [Group H0] [CommGroup TGeom]
    (j : Subgroup.center H0 →* TGeom) (FH0 : H0 →* H0) (FTGeom : TGeom →* TGeom)
    (z omega : Subgroup.center H0)
    (hz : z ≠ 1) (hzz : z * z = 1) (hw : omega ≠ 1) (hwz : omega ≠ z)
    (hwords : Function.Surjective (centreWord z omega))
    (hHz : FH0 (z : H0) = z) (hHw : FH0 (omega : H0) = omega)
    (hTz : FTGeom (j z) = j z) (hTw : FTGeom (j omega) = j omega)
    (hLangH : ∀ h : H0, ∃ a : H0, FH0 a * a⁻¹ = h)
    (hLangT : ∀ t : TGeom, ∃ b : TGeom, FTGeom b * b⁻¹ = t)
    (model : G ≃* targetFixed (diagonalKernel j) (FH0.prodMap FTGeom)
      (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw))
    (T0 : Subgroup G)
    (hN : N = (spinImage j FH0 FTGeom
      (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comap model.toMonoidHom)
    (hT0 : T0 = (torusImage j FH0 FTGeom
      (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comap model.toMonoidHom)
    : ∃ c : O, ∃ xi : Packet N rho, ∃ e : diagonalKernel j ≃ Packet N rho,
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 1 ∧
      (∀ d : O, 0 < Module.finrank ℂ (space rho.realization.representation (U d) (theta d)) ↔ d = c) ∧
      (∀ g : G, e (((boundary j FH0 FTGeom
        (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
          model.toMonoidHom) g) = packetConjugate N rho xi g) ∧
      (∀ (g : G) (chi : Packet N rho),
        0 < Module.finrank ℂ (space chi.val.realization.representation
          (((U c).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
          (conjugatedTheta (MulAut.conjNormal g) ((U c).subgroupOf N)
            (thetaInSubgroup N (U c) (hUN c) (theta c)))) ↔
          chi = e (((boundary j FH0 FTGeom
            (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
              model.toMonoidHom) g)) ∧
      (∀ g h : G,
        e (((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) g) =
        e (((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) h) ↔
          ∃ n : N, ((n : G) * h)⁻¹ * g ∈
            ambientPairStabilizer N ((U c).subgroupOf N)
              (thetaInSubgroup N (U c) (hUN c) (theta c))) := by
  classical
  obtain ⟨c, xi, hlineRho, hcommon, hlines, hinc, _, hinner⟩ :=
    original_y0_pair_assignment
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
  obtain ⟨e, heval, hfibre⟩ := OddDOriginalY0DiagonalPacketR66.original_y0_diagonal_packet
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
      k gComp graph dual oddC cusp staircase hcoordinates hk hgComp hcusp hstaircase
      iota F sDual lineEquiv scalar representative character hfixed hrepresentative
      hconjugation hcentral hclass hscalarNormalForm hscalar hRho
      j FH0 FTGeom z omega hz hzz hw hwz hwords hHz hHw hTz hTw hLangH hLangT
      model T0 hN hT0 xi
  let U0 : Subgroup N := (U c).subgroupOf N
  let eta : Irr U0 := thetaInSubgroup N (U c) (hUN c) (theta c)
  have hbase : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U0 eta) = 1 :=
    (finrank_space_eq rho.realization.representation N (U c) (hUN c) (theta c)).trans hlineRho
  have hxiline : Module.finrank ℂ (space xi.val.realization.representation U0 eta) = 1 :=
    (projector_conjugate_finrank xi.val U0 eta (MulAut.conjNormal (1 : G))).symm.trans (hlines 1)
  obtain ⟨zeta, _, _, huniq⟩ :=
    OddDOriginalProjectorLineR59.exists_unique_projector_line N.subtype rho U0 eta hbase
  have hxizeta : xi.val = zeta := huniq xi.val xi.property (by rw [hxiline]; exact Nat.zero_lt_one)
  have hfix (x : G) (hx : x ∈ ambientPairStabilizer N U0 eta) :
      Irr.automorphism (MulAut.conjNormal x) xi.val = xi.val := by
    have hdim : Module.finrank ℂ
        (space (Irr.automorphism (MulAut.conjNormal x) xi.val).realization.representation U0 eta) = 1 :=
      (pair_finrank xi.val U0 eta (MulAut.conjNormal x) hx).trans hxiline
    have he : (packetConjugate N rho xi x).val = zeta :=
      huniq _ (packetConjugate N rho xi x).property (by
        change 0 < Module.finrank ℂ
          (space (Irr.automorphism (MulAut.conjNormal x) xi.val).realization.representation U0 eta)
        rw [hdim]
        exact Nat.zero_lt_one)
    exact he.trans hxizeta.symm
  let hf := diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw
  let q := (boundary j FH0 FTGeom hf).comp model.toMonoidHom
  obtain ⟨_, hker, hT, _⟩ := OddDOriginalDiagonalAmbientR57.original_ambient_data
    j FH0 FTGeom z omega hz hzz hw hwz hwords hHz hHw hTz hTw hLangH hLangT
    model N T0 hN hT0
  refine ⟨c, xi, e, hlineRho, hcommon, heval, ?_, ?_⟩
  · intro g chi
    rw [heval]
    exact hinc g chi
  · intro g h
    simpa only [heval] using
      literal_orbit_iff N T0 rho xi U0 eta q hker hT hfibre hfix hinner g h

end Feit.OddDOriginalY0LiteralPairOrbitsR66
