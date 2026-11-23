import Feit.OrdinaryFieldMatchedPairR33
import Mathlib.Tactic.Ring

/-! The literal C4 lower application in even C2.  The exceptional automorphism
uses period 2*f; the exchanged principal pair uses its square and period f.
The root-coordinate multiplication law is the precise structural input.
The same u, n=u^k, Lang witness, alpha and upper extension are retained.
Upper extension/return data are internal obligations of the two original
upper constructions, not additional published-input assumptions. -/
noncomputable section
namespace Feit.EvenC2OriginalCyclicLowerR39
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open FieldCyclicTwelveLowerR32
open scoped IsMulCommutative

/-- The two F2 root coordinates give the actual element (1,0) order four. -/
theorem root_coordinate_order {X : Type*} [Group X] (sigma : X →* X)
    (e : ZMod 2 × ZMod 2 → fixed sigma 1) (he : Function.Injective e)
    (hone : e (0, 0) = 1)
    (hmul : ∀ t v t' v' : ZMod 2,
      e (t, v) * e (t', v') = e (t + t', v + v' + t * t')) :
    orderOf (e (1, 0)) = 4 := by
  have hsquare : e (1, 0) ^ 2 = e (0, 1) := by
    calc
      _ = e (1, 0) * e (1, 0) := pow_two _
      _ = e ((1 : ZMod 2) + 1, 0 + 0 + 1 * 1) := hmul 1 0 1 0
      _ = e (0, 1) := by simp only [show (1 : ZMod 2) + 1 = 0 by decide, zero_add, one_mul]
  have hsecond : e (0, 1) ^ 2 = 1 := by
    calc
      _ = e (0, 1) * e (0, 1) := pow_two _
      _ = e ((0 : ZMod 2) + 0, 1 + 1 + 0 * 0) := hmul 0 1 0 1
      _ = e (0, 0) := by simp only [show (1 : ZMod 2) + 1 = 0 by decide, zero_add, zero_mul, add_zero]
      _ = 1 := hone
  have hnot : e (1, 0) ^ 2 ≠ 1 := by
    intro h
    have hp := he (hsquare.symm.trans (h.trans hone.symm))
    have hv := congrArg Prod.snd hp
    norm_num at hv
  have hfour : e (1, 0) ^ 4 = 1 := by
    calc
      _ = (e (1, 0) ^ 2) ^ 2 := pow_mul _ 2 2
      _ = 1 := by rw [hsquare, hsecond]
  exact orderOf_eq_prime_pow (p := 2) (n := 1) hnot hfour

/-- Specialize the existing Lang matching theorem to the SAME fixed C4.
No ordinary-Frobenius or SL3-embedding hypothesis is imposed on sigma. -/
theorem exists_same_phase_matched {X : Type*} [Group X]
    (sigma : X →* X) (r : ℕ) (hr : 0 < r) [Fintype (fixed sigma r)]
    (horder : orderOf (automorphism sigma r hr) = r)
    (hfaith : Function.Injective
      (CyclicLiftSourceTransportR14.action (automorphism sigma r hr)))
    (hLang : ∀ n : X, ∃ a : X, a⁻¹ * sigma^[r] a = n⁻¹)
    (u : fixed sigma 1) (hu : orderOf u = 4)
    (k : ℕ) (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ r = Complex.I ^ k)
    (chi : Irr (fixed sigma r))
    (Z : Irr (Ambient (automorphism sigma r hr)))
    (hZn : ∀ g : fixed sigma r, Z (SemidirectProduct.inl g) = chi g)
    (hBA : BrauerRealisationInput (Ambient (automorphism sigma r hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism sigma r hr)), BrauerRealisationInput H)
    (hreturns : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure (cyclotomicField 4) tau →
      ∃ ell : Ambient (automorphism sigma r hr) ⧸ normal (automorphism sigma r hr) →* ℂˣ,
        Irr.galoisConjugate hBA tau Z = Z.twist
          (ell.comp (QuotientGroup.mk' (normal (automorphism sigma r hr)))) ∧
        (ell (CyclicAutomorphismAmbient.generator (automorphism sigma r hr)) : ℂ) =
          ((tau (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ H : Subgroup (Ambient (automorphism sigma r hr)),
      ∃ P : CyclotomicMatchedPairData (normal (automorphism sigma r hr)) H
        (chi.realization.pullbackOfEquiv (normalEquiv (automorphism sigma r hr)).symm)
        (conjugationImage (normal (automorphism sigma r hr))),
        Nat.card (normal (automorphism sigma r hr) ⊓ H : Subgroup
          (Ambient (automorphism sigma r hr))) = 4 ∧
        IsCyclic (normal (automorphism sigma r hr) ⊓ H : Subgroup
          (Ambient (automorphism sigma r hr))) ∧
        P.alpha.degree = 1 ∧ Function.Injective P.alpha.character ∧
        P.alpha.field = cyclotomicField 4 := by
  let L0 := primeCycle sigma u
  have hcard : Nat.card L0 = 4 := by
    change Nat.card (Subgroup.zpowers (u : X)) = 4; rw [Nat.card_zpowers, Subgroup.orderOf_coe, hu]
  letI : Finite L0 := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  let U : L0 := ⟨(u : X), Subgroup.mem_zpowers _⟩
  have hU : ∀ g : L0, g ∈ Subgroup.zpowers U := by
    intro g
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp g.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨j, Subtype.ext hj⟩
  let lambda0 := CyclicComplexPairingR3.primitiveCharacter U hU
  have hb : Function.Injective lambda0 :=
    CyclicComplexPairingR3.primitiveCharacter_injective U hU
  have hI : (lambda0 U : ℂ) = Complex.I := by
    change (CyclicComplexPairingR3.primitiveCharacter U hU U : ℂ) = _
    rw [CyclicComplexPairingR3.primitiveCharacter_generator, hcard]
    change Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I
    rw [show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I
  let n : L0 := U ^ k
  have hn : (lambda0 n : ℂ) = Complex.I ^ k := by
    change (lambda0 (U ^ k) : ℂ) = _
    rw [map_pow, Units.val_pow_eq_pow_val, hI]
  obtain ⟨a, ha⟩ := hLang (n : X)
  let hL0 := primeCycle_fixed sigma u
  obtain ⟨Y, hY, _⟩ := (LangCarrierSourceR11.source_carrier
    sigma r hr L0 hL0 n a ha horder lambda0 ((alpha : cyclotomicClosure) : ℂ)
    (halpha.trans hn.symm)).2
  let H := carrier sigma r hr L0 hL0 n a ha
  obtain ⟨P, hP⟩ := OrdinaryFieldMatchedPairR33.matched_of_same_upper
    sigma r hr L0 hL0 n a ha horder hfaith chi Z hZn lambda0 hb alpha Y hY.1 hY.2
    (by rw [hcard]; decide) hBA (hBH H)
    (fun tau hfix => hreturns tau (by simpa only [hcard] using hfix))
  let e := (intersectionEquiv sigma r hr L0 hL0 n a ha horder).trans
    (lowerEquiv sigma r hr L0 hL0 n a ha).symm
  refine ⟨H, P, (Nat.card_congr e.toEquiv).trans hcard,
    e.isCyclic.mpr inferInstance, ?_, ?_, ?_⟩
  · rw [hP]
    rfl
  · rw [hP]
    exact OrdinaryFieldMatchedPairR33.lowerCharacter_injective
      sigma r hr L0 hL0 n a ha horder lambda0 hb
  · rw [hP, lowerCharacter_field sigma r hr L0 hL0 n a ha horder lambda0 hb, hcard]

end Feit.EvenC2OriginalCyclicLowerR39
