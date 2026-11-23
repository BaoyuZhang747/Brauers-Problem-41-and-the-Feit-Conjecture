import Feit.OddDOriginalY0LiteralPairOrbitsR66

/-! Unique actual diagonal transport of the original y=0 literal pair N-orbits.
The same common class, constituent and boundary are reused. Every diagonal
value has an actual lift, and every such lift gives the asserted transport. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0UniqueDiagonalTransportR66
open IsotypicStabilizerTraceR2 OrdinaryCyclicPacketSumR6
open OddDOriginalY0PairAssignmentR66 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66 OrdinarySelectedPairInertiaR6
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57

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
/-- The actual diagonal acts simply transitively in the literal every-lift sense. -/
theorem original_y0_unique_diagonal_transport (hs : 2 ≤ s)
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
              (thetaInSubgroup N (U c) (hUN c) (theta c))) ∧
      Function.Surjective ((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) ∧
      (∀ g h : G, ∃! d : diagonalKernel j, ∀ x : G,
        ((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) x = d →
          ∃ n : N, ((n : G) * h)⁻¹ * (x * g) ∈
            ambientPairStabilizer N ((U c).subgroupOf N)
              (thetaInSubgroup N (U c) (hUN c) (theta c))) := by
  classical
  obtain ⟨c, xi, e, hlineRho, hcommon, heval, hinc, horbit⟩ :=
    OddDOriginalY0LiteralPairOrbitsR66.original_y0_literal_pair_orbits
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
      model T0 hN hT0
  let hf := diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw
  let q := (boundary j FH0 FTGeom hf).comp model.toMonoidHom
  have hq : Function.Surjective q :=
    (OddDOriginalDiagonalAmbientR57.original_ambient_data
      j FH0 FTGeom z omega hz hzz hw hwz hwords hHz hHw hTz hTw hLangH hLangT
      model N T0 hN hT0).1
  have hfibre (a b : G) : q a = q b ↔
      ∃ n : N, ((n : G) * b)⁻¹ * a ∈
        ambientPairStabilizer N ((U c).subgroupOf N)
          (thetaInSubgroup N (U c) (hUN c) (theta c)) := by
    constructor
    · intro hab
      exact (horbit a b).mp (congrArg e hab)
    · intro hab
      exact e.injective ((horbit a b).mpr hab)
  refine ⟨c, xi, e, hlineRho, hcommon, heval, hinc, horbit, hq, ?_⟩
  intro g h
  refine ⟨q h * (q g)⁻¹, ?_, ?_⟩
  · intro x hx
    apply (hfibre (x * g) h).mp
    calc
      q (x * g) = q x * q g := map_mul q x g
      _ = (q h * (q g)⁻¹) * q g := congrArg (fun t => t * q g) hx
      _ = q h := inv_mul_cancel_right (q h) (q g)
  · intro d hd
    obtain ⟨x, hx⟩ := hq d
    have hmul : d * q g = q h := by
      calc
        d * q g = q x * q g := congrArg (fun t => t * q g) hx.symm
        _ = q (x * g) := (map_mul q x g).symm
        _ = q h := (hfibre (x * g) h).mpr (hd x hx)
    calc
      d = (d * q g) * (q g)⁻¹ := (mul_inv_cancel_right d (q g)).symm
      _ = q h * (q g)⁻¹ := congrArg (fun t => t * (q g)⁻¹) hmul

end Feit.OddDOriginalY0UniqueDiagonalTransportR66
