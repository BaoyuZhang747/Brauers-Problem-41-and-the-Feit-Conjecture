import Mathlib.Lean.Elab.Term
import Feit.OddDOriginalDistinctTaylorProjectorR59

/-! Repeated-parts determinant components and the SAME-rho Taylor total.

The determinant signs are on the 2*s multiplicity-one spaces and the t-s
multiplicity-two spaces, not on the ALL 2*t split rational Clifford blocks.
The scalar -I has signs (ones,zeros), not the all-ones vector.

OriginalComponentInput is the precise structural presentation at the actual
centralizer and actual rational representative. Its onto/kernel/Frobenius data
remain ORIGINAL APPLICABILITY obligations; they are not registered published
inputs, and this module does not construct an algebraic component model.
The finite quotient count and the all-class Taylor total are derived here.

Taylor's weighted formula uses the SAME connected-centre regular group G/rho,
actual rational wavefront classes, normalized constant local system, prescribed
theta and opposite-class permutation. The single q^2 cusp denominator is reused.
No component cardinality, special denominator, unweighted total or packet
conclusion is an input. No algebraic O2/Clifford background is reconstructed. -/

noncomputable section
set_option Elab.async false
open scoped BigOperators
open Polynomial
namespace Feit.OddDOriginalRepeatedTaylorProjectorR67

open OddDOriginalCuspDenominatorR59

-- Exact retained private declarations; no parent proof is copied or replayed.
local macro "originalKernelCardTwo" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalDistinctComponentR59
    `Feit.OddDOriginalDistinctComponentR59.kernel_card_two)).raw⟩
local macro "originalInducedPairingProjector" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalDistinctTaylorProjectorR59
    `Feit.OddDOriginalDistinctTaylorProjectorR59.induced_pairing_projector)).raw⟩
local macro "originalPairingSum" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalDistinctTaylorProjectorR59
    `Feit.OddDOriginalDistinctTaylorProjectorR59.pairing_sum)).raw⟩

/-- One coordinate for each multiplicity space, before any plane is split. -/
abbrev SignIndex (s t : ℕ) := Fin (2*s) ⊕ Fin (t-s)

def signSum (s t : ℕ) : (SignIndex s t → ZMod 2) →+ ZMod 2 where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

abbrev evenSigns (s t : ℕ) := (signSum s t).ker

/-- Determinants of -I: negative on the lines, positive on the planes. -/
def centralSign (s t : ℕ) : evenSigns s t :=
  ⟨Sum.elim (fun _ => 1) (fun _ => 0), by
    simp [signSum, SignIndex, Fintype.sum_sum_type, Nat.cast_mul,
      show (2 : ZMod 2) = 0 by decide]⟩

/-- The actual repeated component presentation, not a cardinality input. -/
structure OriginalComponentInput {s t : ℕ} {A : Type*} [Group A]
    (projection : Multiplicative (evenSigns s t) →* A) (FA : A →* A) : Prop where
  onto : Function.Surjective projection
  kernel : ∀ v : evenSigns s t,
    projection (Multiplicative.ofAdd v) = 1 ↔ v = 0 ∨ v = centralSign s t
  frobenius : ∀ v, FA (projection v) = projection v

private theorem even_card_factor {s t : ℕ} (hs : 0 < s) :
    Nat.card (evenSigns s t) * 2 = 2^(2*s+(t-s)) := by
  have hf : Function.Surjective (signSum s t) := by
    intro a
    let i : SignIndex s t := Sum.inl ⟨0, by omega⟩
    refine ⟨fun j => if j = i then a else 0, ?_⟩
    simp [signSum, i]
  have he := originalKernelCardTwo (signSum s t) hf
  simpa [Nat.card_fun, Nat.card_zmod, SignIndex, Nat.card_sum] using he

variable {s t : ℕ} {A : Type*} [Group A]
  (projection : Multiplicative (evenSigns s t) →* A) (FA : A →* A)
  (h : OriginalComponentInput projection FA)

include h in
private theorem projection_kernel_card (hs : 0 < s) : Nat.card projection.ker = 2 := by
  let x : projection.ker := ⟨1, by simp⟩
  let y : projection.ker := ⟨Multiplicative.ofAdd (centralSign s t),
    (h.kernel _).mpr (Or.inr rfl)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨x, y, ?_, ?_⟩
  · intro he
    let i : Fin (2*s) := ⟨0, by omega⟩
    have hi := congrArg
      (fun v : projection.ker => (Multiplicative.toAdd v.val).val (Sum.inl i)) he
    have hz : (0 : ZMod 2) = 1 := by simpa [x,y,centralSign] using hi
    exact zero_ne_one hz
  · ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases (h.kernel (Multiplicative.toAdd v.val)).mp v.property with hv | hv
    · left
      apply Subtype.ext
      exact congrArg Multiplicative.ofAdd hv
    · right
      apply Subtype.ext
      exact congrArg Multiplicative.ofAdd hv

include h in
/-- Quotient by the literal nonzero (ones,zeros) sign, in the repeated domain. -/
theorem component_card (hs : 0 < s) (hst : s < t) : Nat.card A = 2^(s+t-2) := by
  have hr : Nat.card projection.range = Nat.card A := by
    rw [projection.range_eq_top_of_surjective h.onto]
    exact Nat.card_congr (Equiv.Set.univ _)
  have hk : 2 * Nat.card A = Nat.card (evenSigns s t) := by
    have hk := projection.ker.card_mul_index
    rw [Subgroup.index_ker, hr, projection_kernel_card projection FA h hs] at hk
    calc
      2 * Nat.card A = Nat.card (Multiplicative (evenSigns s t)) := hk
      _ = Nat.card (evenSigns s t) := Nat.card_congr Multiplicative.ofAdd.symm
  have he := even_card_factor (t := t) hs
  have hp : 2^(2*s+(t-s)) = 2^(s+t-2)*4 := by
    conv_lhs => rw [show 2*s+(t-s) = (s+t-2)+2 by omega]
    rw [pow_add]
    norm_num
  omega

include h in
/-- Frobenius fixes the actual component by its determinant-coordinate square. -/
theorem component_frobenius (a : A) : FA a = a := by
  obtain ⟨v,rfl⟩ := h.onto a
  exact h.frobenius v

/-- Uniformity is supplied structurally at every actual rational representative. -/
theorem all_class_frobenius {C : Type*} {Ac : C → Type*} [∀ c, Group (Ac c)]
    (pc : ∀ c, Multiplicative (evenSigns s t) →* Ac c)
    (Fc : ∀ c, Ac c →* Ac c)
    (hc : ∀ c, OriginalComponentInput (pc c) (Fc c)) :
    ∀ c a, Fc c a = a := by
  intro c a
  exact component_frobenius (pc c) (Fc c) (hc c) a

section Taylor
variable {G : Type} [Group G] [Finite G]

local instance : Finite (ConjClasses G) :=
  Finite.of_surjective ConjClasses.mk ConjClasses.mk_surjective

variable (rho : Irr G) (O : Set (ConjClasses G))
  (r : O → G) (hr : ∀ c, ConjClasses.mk (r c) = c.val)
  (s t : ℕ) (Ac : O → Type) [∀ c, Group (Ac c)]
  (pc : ∀ c, Multiplicative (evenSigns s t) →* Ac c)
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
/-- SAME regular rho and all rational classes in the repeated-parts y1 branch. -/
theorem y1_global_projector_total (hs : 2 ≤ s) (hst : s < t)
    {Dcusp DA OG OH Ocusp : ℚ[X]} {g h c num den : List (ℕ × ℚ)} {a : ℕ}
    (hCusp : OriginalCuspInput s 2 Dcusp Ocusp c)
    (hHook : OriginalHookInput DA a num den) (hg : ValidFactors g) (hh : ValidFactors h)
    (hOG : OG = unitProduct g) (hOH : OH = unitProduct h)
    (hJordan : Drho * OH = OG * Dcusp * DA) :
    ∑ c : O, Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation (U c) (theta c)) = 2^(t-1) := by
  have hs0 : 0 < s := by omega
  have hindex (c : O) : ((Fc c).eqLocus (MonoidHom.id (Ac c))).index = 1 := by
    have he : (Fc c).eqLocus (MonoidHom.id (Ac c)) = ⊤ := by
      apply top_unique
      intro a _
      change Fc c a = a
      exact component_frobenius (pc c) (Fc c) (hc c) a
    rw [he, Subgroup.index_top]
  have hsum : characterInnerProduct (fun g => ∑ c : O, Gamma c g) rho =
      (2 : ℂ)^(s+t-2) / (Drho.trailingCoeff.den : ℂ) := by
    simpa only [hindex, Nat.cast_one, hY, star_one, one_mul,
      component_card (pc c0) (Fc c0) (hc c0) hs0 hst, Nat.cast_pow, Nat.cast_ofNat]
      using hTaylor
  have ht : (∑ c : O, Module.finrank ℂ (IsotypicStabilizerTraceR2.space
      rho.realization.representation (U c) (theta c)) : ℂ) =
        (2 : ℂ)^(s+t-2) / (Drho.trailingCoeff.den : ℂ) := by
    calc
      _ = ∑ c : O, (Module.finrank ℂ (IsotypicStabilizerTraceR2.space
          rho.realization.representation (U c) (theta c)) : ℂ) := by
        simp only [Nat.cast_sum]
      _ = ∑ c : O, characterInnerProduct
          (inducedCharacterFunction (U c) (theta c)) rho := by
        apply Finset.sum_congr rfl
        intro c _
        exact (originalInducedPairingProjector rho (U c) (theta c) (ell c) (hTheta c)).symm
      _ = ∑ c : O, characterInnerProduct (Gamma (opp c)) rho := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hGGGR c]
      _ = ∑ c : O, characterInnerProduct (Gamma c) rho :=
        Fintype.sum_equiv opp _ _ (by intro c; rfl)
      _ = characterInnerProduct (fun g => ∑ c : O, Gamma c g) rho :=
        (originalPairingSum Gamma rho).symm
      _ = _ := hsum
  have hd := y1_jordan_denominator hs0 hCusp hHook hg hh hOG hOH hJordan
  rw [hd, Nat.cast_pow, Nat.cast_ofNat,
    show s+t-2 = (t-1)+(s-1) by omega, pow_add] at ht
  have hp : (2 : ℂ)^(s-1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [mul_div_cancel_right₀ _ hp] at ht
  exact_mod_cast ht
end Taylor
end Feit.OddDOriginalRepeatedTaylorProjectorR67
