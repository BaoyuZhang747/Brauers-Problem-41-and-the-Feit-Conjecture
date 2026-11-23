import Feit.OddDOriginalY0PairAssignmentR66
import Feit.OddDOriginalY0PacketFourR66
import Feit.OddDOriginalDiagonalAmbientR57
import Mathlib.Data.Fintype.EquivFin

/-! The SAME actual regular-embedding boundary parametrizes the original
restriction packet. The map is obtained by descending Clifford conjugation
through its proved kernel, and cardinality only proves this map injective.
The original geometry, component and Taylor inputs remain explicit. A base
constituent is legitimate data here; the later pair-orbit caller chooses it
internally. No N-orbit, field, full-actor or cover conclusion is claimed. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0DiagonalPacketR66
open OddDOriginalY0PairAssignmentR66 OrdinaryCyclicPacketSumR6
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open CentralQuotientFixedObstruction OddDOriginalDiagonalQuotientR57

private theorem character_fixed_on_normal_central_join
    {G : Type} [Group G] [Finite G] (N T0 : Subgroup G) [N.Normal]
    (hT : T0 ≤ Subgroup.center G) (chi : Irr N)
    (x : G) (hx : x ∈ N ⊔ T0) :
    Irr.automorphism (MulAut.conjNormal x) chi = chi := by
  obtain ⟨n, hn, t, ht, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have htn : MulAut.conjNormal t = (1 : MulAut N) := by
    ext y
    change t * (y : G) * t⁻¹ = y
    calc
      t * (y : G) * t⁻¹ = ((y : G) * t) * t⁻¹ :=
        congrArg (fun w : G => w * t⁻¹) (Subgroup.mem_center_iff.mp (hT ht) (y : G)).symm
      _ = y := by simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hnn : Irr.automorphism (MulAut.conjNormal n) chi = chi := by
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro y
    have hy : (MulAut.conjNormal n) y = (⟨n, hn⟩ : N) * y * (⟨n, hn⟩ : N)⁻¹ := by
      apply Subtype.ext
      rfl
    rw [hy]
    exact chi.apply_conj y ⟨n, hn⟩
  rw [← he, map_mul, Irr.automorphism_mul, htn, Irr.automorphism_one, hnn]

private theorem factor_actual_quotient
    {G K : Type} [Group G] [Finite G] [Group K]
    (N T0 : Subgroup G) [N.Normal] (rho : Irr G) (xi : Packet N rho)
    (q : G →* K) (hq : Function.Surjective q)
    (hker : q.ker = N ⊔ T0) (hT : T0 ≤ Subgroup.center G)
    (hcard : Nat.card K = Nat.card (Packet N rho)) :
    ∃ e : K ≃ Packet N rho, ∀ g : G, e (q g) = packetConjugate N rho xi g := by
  classical
  have hfibre (g h : G) (heq : q g = q h) :
      packetConjugate N rho xi g = packetConjugate N rho xi h := by
    have hx : g * h⁻¹ ∈ N ⊔ T0 := by
      rw [← hker]
      change q (g * h⁻¹) = 1
      rw [map_mul, map_inv, heq, mul_inv_cancel]
    have hf := character_fixed_on_normal_central_join N T0 hT
      (Irr.automorphism (MulAut.conjNormal h) xi.val) (g * h⁻¹) hx
    have hm : (MulAut.conjNormal (g * h⁻¹) : MulAut N) * MulAut.conjNormal h =
        MulAut.conjNormal g := by
      rw [← map_mul]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    rw [← Irr.automorphism_mul, hm] at hf
    exact Subtype.ext hf
  let f : K → Packet N rho := fun d => packetConjugate N rho xi (Classical.choose (hq d))
  have heval (g : G) : f (q g) = packetConjugate N rho xi g :=
    hfibre _ _ (Classical.choose_spec (hq (q g)))
  have hsurj : Function.Surjective f := by
    intro chi
    obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho
      xi.val chi.val xi.property chi.property
    exact ⟨q g, (heval g).trans (Subtype.ext hg)⟩
  letI : Finite K := Finite.of_surjective q hq
  letI : Fintype K := Fintype.ofFinite K
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩
  exact ⟨Equiv.ofBijective f hbij, heval⟩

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
/-- The actual boundary parametrizes the SAME original packet. -/
theorem original_y0_diagonal_packet (hs : 2 ≤ s)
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
    (xi : Packet N rho) :
    ∃ e : diagonalKernel j ≃ Packet N rho,
      (∀ g : G, e (((boundary j FH0 FTGeom
        (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
          model.toMonoidHom) g) = packetConjugate N rho xi g) ∧
      (∀ g h : G, packetConjugate N rho xi g = packetConjugate N rho xi h ↔
        ((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) g =
        ((boundary j FH0 FTGeom
          (diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw)).comp
            model.toMonoidHom) h) := by
  have hpacket : Nat.card (Packet N rho) = 4 :=
    OddDOriginalY0PacketFourR66.original_y0_packet_four
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
      k gComp graph dual oddC cusp staircase hcoordinates hk hgComp hcusp hstaircase
      iota F sDual lineEquiv scalar representative character hfixed hrepresentative
      hconjugation hcentral hclass hscalarNormalForm hscalar hRho
  let hf := diagonal_fixed j FH0 FTGeom z omega hwords hHz hHw hTz hTw
  let q := (boundary j FH0 FTGeom hf).comp model.toMonoidHom
  have hdata : Function.Surjective q ∧ q.ker = N ⊔ T0 ∧
      T0 ≤ Subgroup.center G ∧ Nat.card (diagonalKernel j) = 4 :=
    OddDOriginalDiagonalAmbientR57.original_ambient_data
      j FH0 FTGeom z omega hz hzz hw hwz hwords hHz hHw hTz hTw hLangH hLangT
      model N T0 hN hT0
  obtain ⟨hq, hker, hT, hcard⟩ := hdata
  obtain ⟨e, he⟩ := factor_actual_quotient N T0 rho xi q hq hker hT (hcard.trans hpacket.symm)
  refine ⟨e, he, ?_⟩
  intro g h
  constructor
  · intro hh
    apply e.injective
    exact (he g).trans (hh.trans (he h).symm)
  · intro hh
    exact (he g).symm.trans ((congrArg e hh).trans (he h))

end Feit.OddDOriginalY0DiagonalPacketR66
