import Feit.OddDOriginalDistinctComponentR59
import Feit.OddDOriginalCuspDenominatorR59
import Feit.FiniteInductionPairingR3
import Feit.IsotypicStabilizerTraceR2

/-! The original all-rational-class Taylor sum.
G is the SAME regular finite fixed group, rho its SAME irreducible character.
O is literally the subset of ConjClasses G in the actual F-fixed wavefront
orbit, with representative r c. It is not the restriction packet.

Every hc is the actual determinant-sign component presentation at r c.
hTaylor is the uniform weighted Taylor15.4 formula, not a selected total.
hY uses the SAME canonically normalized constant local system: retained TCM8
common root-of-unity/positivity argument, not arbitrary Frobenius normalization.

hGGGR is the original ECT5/J18--19 attachment, not the raw source181 theorem:
for each actual pair phi_spr=2*Cayley, e=X-adjoint with e-adjoint=X,
u=phi_spr^-1(X-adjoint), and opp(c) is its rational class. The prescribed psi
and trace functional agree literally. No individual class equals its opposite
is assumed. No extra degree-one factor or packet indexing is used.

The raw degree-polynomial inputs keep complete-data GM2.5.11 distinct from
source152[184]'s numerical identity. Original s>=2,t<=s and cusp parity/rank
conditions remain the actual applicability domain. y1 has one q^2 cusp;
y0 has two q cusps and equal-cuspidal tau=0. No repeated-parts extension.
The later U<=N transport/line/packet/field/cover application is separate. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
open Polynomial
namespace Feit.OddDOriginalDistinctTaylorProjectorR59

open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59

variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

private theorem induced_pairing_projector (rho : Irr G) (U : Subgroup G)
    (theta : Irr U) (ell : U →* ℂˣ) (hTheta : ∀ u, theta u = (ell u : ℂ)) :
    characterInnerProduct (inducedCharacterFunction U theta) rho =
      (Module.finrank ℂ (IsotypicStabilizerTraceR2.space
        rho.realization.representation U theta) : ℂ) := by
  let : Fintype U := Fintype.ofFinite U
  have hOne : theta 1 = 1 := by rw [hTheta]; simp only [map_one, Units.val_one]
  rw [FiniteInductionPairingR3.induced_irr_irr]
  have ht := IsotypicStabilizerTraceR2.character_formula
    rho.realization.representation U theta 1
  have hchar : rho.realization.representation.character = (rho : G → ℂ) :=
    rho.realization_character
  have ht' : (Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation U theta) : ℂ) =
      (Nat.card U : ℂ)⁻¹ * ∑ u : U, theta u⁻¹ * rho (u : G) := by
    simpa only [Representation.char_one, map_one, one_mul, hOne,
      one_div, hchar] using ht
  simpa only [characterInnerProduct, mul_comm] using ht'.symm

private theorem pairing_sum {I : Type*} [Fintype I]
    (Gamma : I → G → ℂ) (rho : G → ℂ) :
    characterInnerProduct (fun g => ∑ i, Gamma i g) rho =
      ∑ i, characterInnerProduct (Gamma i) rho := by
  unfold characterInnerProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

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

include hc hTaylor hY hTheta hGGGR in
private theorem projector_total_ratio (hs : 0 < s) :
    (∑ c : O, Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation (U c) (theta c)) : ℂ) =
        (2 : ℂ)^(2*s-2) / (Drho.trailingCoeff.den : ℂ) := by
  have hindex (c : O) : ((Fc c).eqLocus (MonoidHom.id (Ac c))).index = 1 := by
    have he : (Fc c).eqLocus (MonoidHom.id (Ac c)) = ⊤ := by
      apply top_unique
      intro a _
      change Fc c a = a
      exact component_frobenius (pc c) (Fc c) (hc c) a
    rw [he, Subgroup.index_top]
  have hsum : characterInnerProduct (fun g => ∑ c : O, Gamma c g) rho =
      (2 : ℂ)^(2*s-2) / (Drho.trailingCoeff.den : ℂ) := by
    simpa only [hindex, Nat.cast_one, hY, star_one, one_mul,
      component_card (pc c0) (Fc c0) (hc c0) hs, Nat.cast_pow, Nat.cast_ofNat]
      using hTaylor
  calc
    _ = ∑ c : O, (Module.finrank ℂ (IsotypicStabilizerTraceR2.space
        rho.realization.representation (U c) (theta c)) : ℂ) := by
      simp only [Nat.cast_sum]
    _ = ∑ c : O, characterInnerProduct
        (inducedCharacterFunction (U c) (theta c)) rho := by
      apply Finset.sum_congr rfl
      intro c _
      exact (induced_pairing_projector rho (U c) (theta c) (ell c) (hTheta c)).symm
    _ = ∑ c : O, characterInnerProduct (Gamma (opp c)) rho := by
      apply Finset.sum_congr rfl
      intro c _
      rw [hGGGR c]
    _ = ∑ c : O, characterInnerProduct (Gamma c) rho :=
      Fintype.sum_equiv opp _ _ (by intro c; rfl)
    _ = characterInnerProduct (fun g => ∑ c : O, Gamma c g) rho :=
      (pairing_sum Gamma rho).symm
    _ = _ := hsum

include hr hc hTaylor hY hTheta hGGGR in
/-- SAME regular rho, every rational class, one actual q^2 cusp. -/
theorem y1_global_projector_total (hs : 2 ≤ s)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA) :
    ∑ c : O, Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation (U c) (theta c)) = 2^(s-1) := by
  have hs0 : 0 < s := by omega
  have hd := y1_jordan_denominator hs0 hCusp hHook hg hh hOG hOH hJordan
  have ht := projector_total_ratio rho O s Ac pc Fc hc c0 Drho Gamma Y hTaylor hY
    U theta ell hTheta opp hGGGR hs0
  rw [hd, Nat.cast_pow, Nat.cast_ofNat,
    show 2*s-2 = (s-1)+(s-1) by omega, pow_add] at ht
  have hp : (2 : ℂ)^(s-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_right₀ _ hp] at ht
  exact_mod_cast ht

include hr hc hTaylor hY hTheta hGGGR in
/-- SAME regular rho, every rational class, two actual q cusps. -/
theorem y0_global_projector_total (hs : 2 ≤ s)
    {D1 D2 DA OG OH O1 O2 : ℚ[X]}
    {g h c1 c2 num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp1 : OriginalCuspInput s 1 D1 O1 c1)
    (hCusp2 : OriginalCuspInput s 1 D2 O2 c2)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * D1 * D2 * DA) :
    ∑ c : O, Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation (U c) (theta c)) = 1 := by
  have hs0 : 0 < s := by omega
  have hd := y0_jordan_denominator hs0 hCusp1 hCusp2 hHook hg hh hOG hOH hJordan
  have ht := projector_total_ratio rho O s Ac pc Fc hc c0 Drho Gamma Y hTaylor hY
    U theta ell hTheta opp hGGGR hs0
  rw [hd, Nat.cast_pow, Nat.cast_ofNat,
    show 2*s-2 = 2*(s-1) by omega] at ht
  rw [div_self (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))] at ht
  exact_mod_cast ht

end Feit.OddDOriginalDistinctTaylorProjectorR59
