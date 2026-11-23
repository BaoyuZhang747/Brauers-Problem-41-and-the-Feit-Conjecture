import Feit.OddDOriginalY0RestrictionMultiplicityR66
import Feit.OddDOriginalComponentTwistsR55
import Feit.OrdinaryCyclicPacketSumR6
import Feit.OrdinaryAbelianQuotientTwistSumR12
import Feit.OrdinaryFiniteCharacterExpansionR6

/-! Four constituents in the original equal-cuspidal y=0 restriction.
Raw Taylor data derive coefficient one for every constituent of SAME rho.
The literal finite expansion and finite-abelian quotient twist sum identify
its packet with its selftwist count. Original component/dual/Jordan data
compute that count as four, including either C4 or C2 x C2 normal form.
No packet cardinality, norm, multiplicity, projector line or regular action
is supplied as an original input. The actual rho/Jordan identification and
all original dictionaries remain explicit; unique N-orbit and cover remain separate. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0PacketFourR66
open IsotypicStabilizerTraceR2 OddDOriginalDistinctComponentR59
open OddDOriginalCuspDenominatorR59

private theorem packet_card_eq_selftwists_of_coefficients
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsMulCommutative (G ⧸ N)] (rho : Irr G)
    (hcoeff : ∀ chi : Irr N, Irr.LiesAbove N.subtype chi rho →
      characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1) :
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) =
      Nat.card {ell : G ⧸ N →* ℂˣ //
        rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (Irr N) := Fintype.ofFinite _
  letI : Fintype (G ⧸ N →* ℂˣ) := Fintype.ofFinite _
  let v := OrdinaryVirtualExpansionR2.character (rho.realization.representation.comp N.subtype)
  have hc (chi : Irr N) : (v chi : ℂ) =
      if Irr.LiesAbove N.subtype chi rho then 1 else 0 := by
    have he := OrdinaryVirtualExpansionR2.coefficient_pairing
      (rho.realization.representation.comp N.subtype) chi
    change (v chi : ℂ) = characterInnerProduct (chi : N → ℂ)
      (rho.realization.character ∘ N.subtype) at he
    rw [Irr.realization_character] at he
    rw [he]
    by_cases ha : Irr.LiesAbove N.subtype chi rho
    · rw [if_pos ha]
      exact hcoeff chi ha
    · rw [if_neg ha]
      exact not_ne_iff.mp ha
  have hres : (rho : G → ℂ) ∘ N.subtype =
      fun n => ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho, chi.val n := by
    funext n
    change rho n = _
    have hv : VirtualCharacter.character v n = rho n := by
      have he := congrFun (OrdinaryVirtualExpansionR2.character_values
        (rho.realization.representation.comp N.subtype)) n
      exact he.trans (congrFun rho.realization_character n)
    rw [← hv]
    change v.sum (fun chi z => (z : ℂ) * chi n) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp_rw [hc]
    have hs := Finset.sum_subtype
      (p := fun chi : Irr N => Irr.LiesAbove N.subtype chi rho)
      (F := (inferInstance : Fintype (OrdinaryCyclicPacketSumR6.Packet N rho)))
      (Finset.univ.filter (fun chi : Irr N => Irr.LiesAbove N.subtype chi rho))
      (fun chi => by simp) (fun chi => chi n)
    simpa only [Finset.sum_filter, ite_mul, one_mul, zero_mul] using hs
  have hnorm : characterInnerProduct ((rho : G → ℂ) ∘ N.subtype)
      ((rho : G → ℂ) ∘ N.subtype) =
      (Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) : ℂ) := by
    calc
      _ = characterInnerProduct
          (fun n => ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho, chi.val n)
          ((rho : G → ℂ) ∘ N.subtype) :=
        congrArg (fun f : N → ℂ => characterInnerProduct f
          ((rho : G → ℂ) ∘ N.subtype)) hres
      _ = ∑ chi : OrdinaryCyclicPacketSumR6.Packet N rho,
          characterInnerProduct (chi.val : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) := by
        unfold characterInnerProduct
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        have hp (chi : OrdinaryCyclicPacketSumR6.Packet N rho) :
            characterInnerProduct (chi.val : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 :=
          hcoeff chi.val chi.property
        simp_rw [hp]
        simp [Nat.card_eq_fintype_card]
  apply Nat.cast_injective (R := ℂ)
  rw [← hnorm, ← OrdinaryAbelianQuotientTwistSumR12.sum_quotient_twist_pairing N]
  have hv (ell : G ⧸ N →* ℂˣ) :
      (fun g => (ell (QuotientGroup.mk' N g) : ℂ) * rho g) =
        (rho.twist (ell.comp (QuotientGroup.mk' N)) : G → ℂ) := by
    funext g
    simp only [Irr.twist_apply, MonoidHom.comp_apply, mul_comm]
  simp_rw [hv, OrdinaryFiniteCharacterExpansionR6.irreducible_pairing]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  norm_cast
  simp [eq_comm]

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
/-- Four actual constituents of SAME original rho; no packet-size outcome input. -/
theorem original_y0_packet_four (hs : 2 ≤ s)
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
    (hRho : rho = character sDual (cusp, cusp, staircase)) :
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) = 4 := by
  have hcoeff (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
      characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 :=
    OddDOriginalY0RestrictionMultiplicityR66.original_y0_restriction_pairing_eq_one
      (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
      (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
      (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
      (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
      (opp := opp) (hGGGR := hGGGR)
      hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN chi hchi
  calc
    Nat.card (OrdinaryCyclicPacketSumR6.Packet N rho) =
        Nat.card {ell : G ⧸ N →* ℂˣ //
          rho.twist (ell.comp (QuotientGroup.mk' N)) = rho} :=
      packet_card_eq_selftwists_of_coefficients N rho hcoeff
    _ = 4 := by
      rw [hRho]
      exact OddDOriginalComponentTwistsR55.original_self_twists_card
        k gComp graph dual oddC cusp staircase hcoordinates hk hgComp hcusp hstaircase
        N iota F sDual lineEquiv scalar representative character hfixed hrepresentative
        hconjugation hcentral hclass hscalarNormalForm hscalar

end Feit.OddDOriginalY0PacketFourR66
