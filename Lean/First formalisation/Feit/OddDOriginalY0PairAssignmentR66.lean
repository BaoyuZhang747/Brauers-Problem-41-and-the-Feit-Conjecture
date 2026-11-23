import Feit.OddDOriginalY0CommonClassR66
import Feit.OddDOriginalProjectorLineR59
import Feit.OddDOriginalProjectedTransportR55

/-! Actual y=0 incidence on all G-conjugates of one common class.
The assignment is the existing Clifford orbit map. Projector covariance
and the derived rho line give unique positive incidence; Clifford gives
surjectivity and inner invariance gives N-left invariance. Duplicate
literal pairs and their N-orbit quotient remain separate, as do diagonal
action, field, full actor and cover conclusions. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
open Polynomial
namespace Feit.OddDOriginalY0PairAssignmentR66
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open OddDOriginalY0GivenPairLineR66 OddDOriginalY0CommonClassR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

/-- Actual Clifford conjugation retaining SAME packet membership. -/
def packetConjugate {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (rho : Irr G)
    (xi : {chi : Irr N // Irr.LiesAbove N.subtype chi rho}) (g : G) :
    {chi : Irr N // Irr.LiesAbove N.subtype chi rho} :=
  ⟨Irr.automorphism (MulAut.conjNormal g) xi.val, by
    change characterInnerProduct (Irr.automorphism (MulAut.conjNormal g) xi.val : N → ℂ)
      ((rho : G → ℂ) ∘ N.subtype) ≠ 0
    rw [OrdinaryCliffordOrbitR3.pairing_conjugate]
    exact xi.property⟩

/-- Conjugating BOTH actual subgroup and theta transports the projector. -/
theorem projector_conjugate_finrank
    {A : Type} [Group A] [Finite A]
    (chi : Irr A) (U : Subgroup A) (theta : Irr U) (a : MulAut A) :
    Module.finrank ℂ (space (Irr.automorphism a chi).realization.representation
      (U.map a.toMonoidHom) (conjugatedTheta a U theta)) =
      Module.finrank ℂ (space chi.realization.representation U theta) := by
  let e : U ≃* U.map a.toMonoidHom := a.subgroupMap U
  have ht := OddDOriginalProjectedTransportR55.projected_character_transport
    U (U.map a.toMonoidHom) theta (conjugatedTheta a U theta) a e
    (MulEquiv.refl PUnit)
    (1 : PUnit →* stabilizer U theta)
    (1 : PUnit →* stabilizer (U.map a.toMonoidHom) (conjugatedTheta a U theta))
    (by intro u; rfl)
    (by intro d; exact (map_one a).symm)
    (by
      intro u
      change VirtualFiberProduct.pullbackIrr e.symm theta (e u) = theta u
      rw [VirtualFiberProduct.pullbackIrr_apply, e.symm_apply_apply])
    chi (Irr.automorphism a chi)
    (by intro n; rw [Irr.automorphism_apply, a.symm_apply_apply])
    (1 : PUnit)
  change (representation (Irr.automorphism a chi).realization.representation
      (U.map a.toMonoidHom) (conjugatedTheta a U theta)).character 1 =
    (representation chi.realization.representation U theta).character 1 at ht
  rw [Representation.char_one, Representation.char_one] at ht
  exact_mod_cast ht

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
/-- Actual unique pair incidence and N-invariant surjective assignment. -/
theorem original_y0_pair_assignment (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA)
    (N : Subgroup G) [N.Normal] (hUN : ∀ c, U c ≤ N)
    : ∃ c : O, ∃ xi : {chi : Irr N // Irr.LiesAbove N.subtype chi rho},
      Module.finrank ℂ (space rho.realization.representation (U c) (theta c)) = 1 ∧
      (∀ d : O, 0 < Module.finrank ℂ (space rho.realization.representation (U d) (theta d)) ↔ d = c) ∧
      (∀ g : G, Module.finrank ℂ
        (space (packetConjugate N rho xi g).val.realization.representation
          (((U c).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
          (conjugatedTheta (MulAut.conjNormal g) ((U c).subgroupOf N)
            (thetaInSubgroup N (U c) (hUN c) (theta c)))) = 1) ∧
      (∀ (g : G) (chi : {chi : Irr N // Irr.LiesAbove N.subtype chi rho}),
        0 < Module.finrank ℂ (space chi.val.realization.representation
          (((U c).subgroupOf N).map (MulAut.conjNormal g).toMonoidHom)
          (conjugatedTheta (MulAut.conjNormal g) ((U c).subgroupOf N)
            (thetaInSubgroup N (U c) (hUN c) (theta c)))) ↔
          chi = packetConjugate N rho xi g) ∧
      Function.Surjective (packetConjugate N rho xi) ∧
      ∀ (n : N) (g : G),
        packetConjugate N rho xi ((n : G) * g) = packetConjugate N rho xi g := by
  classical
  obtain ⟨c, hc, hunique, _⟩ := original_y0_common_supported_class
    (rho := rho) (O := O) (r := r) (hr := hr) (s := s) (Ac := Ac)
    (pc := pc) (Fc := Fc) (hc := hc) (c0 := c0) (Drho := Drho)
    (Gamma := Gamma) (Y := Y) (hTaylor := hTaylor) (hY := hY)
    (U := U) (theta := theta) (ell := ell) (hTheta := hTheta)
    (opp := opp) (hGGGR := hGGGR)
    hs hCusp1 hCusp2 hHook hg hh hOG hOH hJordan N hUN
  let U0 : Subgroup N := (U c).subgroupOf N
  let theta0 : Irr U0 := thetaInSubgroup N (U c) (hUN c) (theta c)
  have hbase : Module.finrank ℂ
      (space (rho.realization.representation.comp N.subtype) U0 theta0) = 1 :=
    (finrank_space_eq rho.realization.representation N (U c) (hUN c) (theta c)).trans hc
  obtain ⟨xi, hxi, hxiline, _⟩ :=
    OddDOriginalProjectorLineR59.exists_unique_projector_line N.subtype rho U0 theta0 hbase
  let p : {chi : Irr N // Irr.LiesAbove N.subtype chi rho} := ⟨xi, hxi⟩
  have hline (g : G) : Module.finrank ℂ
      (space (packetConjugate N rho p g).val.realization.representation
        (U0.map (MulAut.conjNormal g).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal g) U0 theta0)) = 1 :=
    (projector_conjugate_finrank xi U0 theta0 (MulAut.conjNormal g)).trans hxiline
  refine ⟨c, p, hc, hunique, hline, ?_, ?_, ?_⟩
  · intro g chi
    have hrhog : Module.finrank ℂ
        (space (rho.realization.representation.comp N.subtype)
          (U0.map (MulAut.conjNormal g).toMonoidHom)
          (conjugatedTheta (MulAut.conjNormal g) U0 theta0)) = 1 :=
      (rho_projector_conjugate_finrank N rho U0 theta0 g).trans hbase
    obtain ⟨zeta, hzeta, _, hzetaUnique⟩ :=
      OddDOriginalProjectorLineR59.exists_unique_projector_line N.subtype rho
        (U0.map (MulAut.conjNormal g).toMonoidHom)
        (conjugatedTheta (MulAut.conjNormal g) U0 theta0) hrhog
    have hpzeta : (packetConjugate N rho p g).val = zeta :=
      hzetaUnique _ (packetConjugate N rho p g).property (by
        rw [hline]
        exact Nat.zero_lt_one)
    constructor
    · intro hpos
      apply Subtype.ext
      exact (hzetaUnique chi.val chi.property hpos).trans hpzeta.symm
    · intro heq
      rw [heq, hline]
      exact Nat.zero_lt_one
  · intro chi
    obtain ⟨g, hg⟩ := OrdinaryCliffordOrbitR3.constituents_conjugate
      N rho xi chi.val hxi chi.property
    exact ⟨g, Subtype.ext hg⟩
  · intro n g
    apply Subtype.ext
    change Irr.automorphism (MulAut.conjNormal ((n : G) * g)) xi =
      Irr.automorphism (MulAut.conjNormal g) xi
    rw [map_mul, Irr.automorphism_mul]
    apply (Irr.automorphism_eq_self_iff _ _).mpr
    intro x
    have he : (MulAut.conjNormal (n : G)) x = n * x * n⁻¹ := by
      apply Subtype.ext
      rfl
    rw [he]
    exact (Irr.automorphism (MulAut.conjNormal g) xi).apply_conj x n

end Feit.OddDOriginalY0PairAssignmentR66
