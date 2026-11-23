import Feit.OddDOriginalDistinctTaylorProjectorR59
import Feit.OddDOriginalProjectorLineR59
import Feit.OddDOriginalSubgroupProjectorTransportR65
import Feit.OrdinaryCliffordOrbitR3

/-! Ordinary restriction multiplicity one in the original y=0 case.
The raw Taylor data produce a line in the SAME rho restricted to N.
The existing projected-packet theorem yields an actual constituent with
ordinary coefficient one, and ordinary Clifford conjugacy carries this
coefficient to every GIVEN constituent. No multiplicity, packet size,
positive-pair, line or selected-conjugator outcome is an original input.
This does not give packet cardinality, regular D-action, unique N-orbit,
field or cover. Original Taylor/component/degree dictionaries remain explicit. -/

noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0RestrictionMultiplicityR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

/-- A literal rho-projector line forces ordinary restriction coefficient one
for every GIVEN constituent of the SAME normal subgroup restriction. -/
theorem restriction_pairing_eq_one_of_projector_line
    {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G)
    (U : Subgroup N) (theta : Irr U)
    (hline : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U theta) = 1)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 := by
  let eta : Irr PUnit := Irr.ofOrdinary
    (OrdinaryIrreducibleCharacter.ofLinearCharacter (1 : PUnit →* ℂˣ))
  have heta : (eta : PUnit → ℂ) = fun _ => 1 := by
    funext x
    change (OrdinaryIrreducibleCharacter.ofLinearCharacter
      (1 : PUnit →* ℂˣ)).character x = 1
    simp
  have htrace : Representation.character
      ((representation (rho.realization.representation.comp N.subtype) U theta).comp
        (1 : PUnit →* stabilizer U theta)) =
      fun _ => (Module.finrank ℂ
        (space (rho.realization.representation.comp N.subtype) U theta) : ℂ) := by
    funext x
    change (representation (rho.realization.representation.comp N.subtype) U theta).character 1 = _
    exact Representation.char_one _
  have htotal : characterInnerProduct (eta : PUnit → ℂ)
      (Representation.character
        ((representation (rho.realization.representation.comp N.subtype) U theta).comp
          (1 : PUnit →* stabilizer U theta))) = 1 := by
    rw [heta, htrace, hline]
    simp [characterInnerProduct]
  obtain ⟨xi, hxi, _, _⟩ :=
    OddDOriginalProjectedPacketR55.exists_unique_projected_packet
      N.subtype rho U theta (1 : PUnit →* stabilizer U theta) eta htotal
  have hxiOccurs : Irr.LiesAbove N.subtype xi rho := by
    change characterInnerProduct (xi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [hxi]
    exact one_ne_zero
  obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate N rho xi chi hxiOccurs hchi
  rw [← hg]
  exact (OrdinaryCliffordOrbitR3.pairing_conjugate N rho xi g).trans hxi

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
/-- The original all-class y=0 Taylor inputs force multiplicity one for every
GIVEN chi below SAME rho. The supported pair and rho line are derived. -/
theorem original_y0_restriction_pairing_eq_one (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    (chi : Irr N) (hchi : Irr.LiesAbove N.subtype chi rho) :
    characterInnerProduct (chi : N → ℂ) ((rho : G → ℂ) ∘ N.subtype) = 1 := by
  have htotal := OddDOriginalDistinctTaylorProjectorR59.y0_global_projector_total
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan
  have hsumpos : 0 < ∑ c : O,
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) := by
    rw [htotal]
    exact Nat.zero_lt_one
  obtain ⟨c, _, hpos⟩ := Finset.sum_pos_iff.mp hsumpos
  have hupper : Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) ≤ 1 := by
    rw [← htotal]
    exact Finset.single_le_sum
      (f := fun d : O => Module.finrank ℂ (space rho.realization.representation (U d) (theta d)))
      (fun d _ => Nat.zero_le _) (Finset.mem_univ c)
  have hlineG : Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 1 := by
    omega
  have hlineN : Module.finrank ℂ (space (rho.realization.representation.comp N.subtype)
      ((U c).subgroupOf N) (thetaInSubgroup N (U c) (hUN c) (theta c))) = 1 :=
    (finrank_space_eq rho.realization.representation N (U c) (hUN c) (theta c)).trans hlineG
  exact restriction_pairing_eq_one_of_projector_line N rho ((U c).subgroupOf N)
    (thetaInSubgroup N (U c) (hUN c) (theta c)) hlineN chi hchi

end Feit.OddDOriginalY0RestrictionMultiplicityR66
