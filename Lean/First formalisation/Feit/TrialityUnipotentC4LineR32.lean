import Feit.TrialityUnipotentNormCarrierR32
import Feit.FaithfulCyclicCharacterExtensionR12
import Feit.CyclicNormCarrierGalois
import Feit.FiniteCyclicCarrierReturn
import Mathlib.Tactic.Ring

/-! The faithful C4 line and its extension on the SAME norm word.
The exact word power is an intermediate deduction from the original norm
carrier, never a new source input. The prescribed alpha remains fixed before
every coefficient automorphism and quotient line. -/
noncomputable section
set_option Elab.async false
namespace Feit.TrialityUnipotentC4LineR32
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32
open scoped IsMulCommutative

variable {S : Type*} [Group S] [Finite S]

def lowerGenerator (phi : MulAut S) (u : S) : lower phi u :=
  ⟨SemidirectProduct.inl u, Subgroup.mem_zpowers _⟩

theorem lowerGenerator_spans (phi : MulAut S) (u : S) :
    ∀ g : lower phi u, g ∈ Subgroup.zpowers (lowerGenerator phi u) := by
  intro g
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext hk⟩

/-- Constructed output data; this structure is not a published-input predicate. -/
structure Data (phi : MulAut S) (u x : S) (alpha : cyclotomicClosureˣ) where
  beta : lower phi u →* ℂˣ
  faithful : Function.Injective beta
  field : characterField (fun g => (beta g : ℂ)) = cyclotomicField 4
  beta_value : (beta (lowerGenerator phi u) : ℂ) = Complex.I
  Y : CyclicNormCarrier.carrier (lower phi u) (word phi x) →* ℂˣ
  restriction : Y.comp (Subgroup.inclusion (CyclicNormCarrier.le_carrier
    (lower phi u) (word phi x))) = beta
  generator_value : Y (CyclicNormCarrier.generator (lower phi u) (word phi x)) =
    Units.map cyclotomicClosure.subtype.toMonoidHom alpha
  returns : ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure),
    FixesFieldInCyclotomicClosure (cyclotomicField 4) sigma →
    ∀ ell : Ambient phi ⧸ normal phi →* ℂˣ,
    ell (CyclicAutomorphismAmbient.generator phi) =
      CyclotomicKummerCocycle.complexRatio alpha sigma →
    LinearCharacterGalois.coefficient sigma Y =
      (ell.comp ((QuotientGroup.mk' (normal phi)).comp
        (CyclicNormCarrier.carrier (lower phi u) (word phi x)).subtype)) * Y

theorem exists_fourth_line (phi : MulAut S) (u : S) (hu : orderOf u = 4) :
    ∃ beta : lower phi u →* ℂˣ, Function.Injective beta ∧
      characterField (fun g => (beta g : ℂ)) = cyclotomicField 4 ∧
      (beta (lowerGenerator phi u) : ℂ) = Complex.I := by
  letI : IsMulCommutative (lower phi u) := by
    change IsMulCommutative (Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi))
    infer_instance
  letI : IsCyclic (lower phi u) := by
    change IsCyclic (Subgroup.zpowers (SemidirectProduct.inl u : Ambient phi))
    infer_instance
  let beta := CyclicComplexPairingR3.primitiveCharacter
    (lowerGenerator phi u) (lowerGenerator_spans phi u)
  have hb := CyclicComplexPairingR3.primitiveCharacter_injective
    (lowerGenerator phi u) (lowerGenerator_spans phi u)
  have hcard := lower_card phi u hu
  refine ⟨beta, hb, ?_, ?_⟩
  · simpa only [hcard] using FaithfulCyclicCharacterExtensionR12.faithful_field beta hb
  · change (CyclicComplexPairingR3.primitiveCharacter
      (lowerGenerator phi u) (lowerGenerator_spans phi u) (lowerGenerator phi u) : ℂ) = _
    rw [CyclicComplexPairingR3.primitiveCharacter_generator, hcard]
    change Complex.exp (2 * Real.pi * Complex.I / 4) = Complex.I
    rw [show (2 * Real.pi * Complex.I / 4 : ℂ) = Real.pi / 2 * Complex.I by ring]
    exact Complex.exp_pi_div_two_mul_I

/-- Apply the existing line constructor to a derived power of the same word. -/
theorem line_of_word_power (phi : MulAut S) (u x : S) (hu : orderOf u = 4)
    (hfu : phi u = u) (hx : Commute x u) (r k : ℕ) (hphi : orderOf phi = r)
    (hpower : word phi x ^ r = SemidirectProduct.inl (u ^ k))
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ r = Complex.I ^ k) :
    Nonempty (Data phi u x alpha) := by
  obtain ⟨beta, hb, hfield, hI⟩ := exists_fourth_line phi u hu
  have hc := word_centralizes phi u x hfu hx
  have hper : CyclicNormCarrier.period (normal phi) (word phi x) = r := by
    change orderOf (QuotientGroup.mk' (normal phi) (word phi x)) = r
    rw [quotient_word, generator_order, hphi]
  have hp : word phi x ^ CyclicNormCarrier.period (normal phi) (word phi x) ∈ lower phi u := by
    rw [hper, hpower]
    simpa only [map_pow] using (lower phi u).pow_mem (Subgroup.mem_zpowers
      (SemidirectProduct.inl u : Ambient phi)) k
  have hv : (⟨word phi x ^ CyclicNormCarrier.period (normal phi) (word phi x), hp⟩ :
      lower phi u) = lowerGenerator phi u ^ k := by
    apply Subtype.ext
    change word phi x ^ CyclicNormCarrier.period (normal phi) (word phi x) =
      (SemidirectProduct.inl u : Ambient phi) ^ k
    rw [hper, hpower, map_pow]
  have hbeta : (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) ^
      CyclicNormCarrier.period (normal phi) (word phi x) =
        beta ⟨word phi x ^ CyclicNormCarrier.period (normal phi) (word phi x), hp⟩ := by
    apply Units.ext
    change ((alpha : cyclotomicClosure) : ℂ) ^
      CyclicNormCarrier.period (normal phi) (word phi x) = _
    rw [hv, map_pow, Units.val_pow_eq_pow_val, hI, hper, halpha]
  let Y := CyclicNormCarrier.line (normal phi) (lower phi u) (word phi x)
    (lower_le_normal phi u) hc hp beta
    (Units.map cyclotomicClosure.subtype.toMonoidHom alpha) hbeta
  refine ⟨{
    beta := beta
    faithful := hb
    field := hfield
    beta_value := hI
    Y := Y
    restriction := ?_
    generator_value := ?_
    returns := ?_ }⟩
  · apply MonoidHom.ext
    intro g
    exact CyclicNormCarrier.line_subgroup (normal phi) (lower phi u) (word phi x)
      (lower_le_normal phi u) hc hp beta _ hbeta g
  · exact CyclicNormCarrier.line_generator (normal phi) (lower phi u) (word phi x)
      (lower_le_normal phi u) hc hp beta _ hbeta
  · intro sigma hsigma ell hell
    apply CyclicNormCarrier.coefficient_line_return (normal phi) (lower phi u) (word phi x)
      (lower_le_normal phi u) hc hp beta alpha hbeta sigma ell
    · exact FiniteCyclicCarrier.coefficient_fixed_of_field (lower phi u) beta
        (cyclotomicField 4) hfield.le sigma hsigma
    · simpa only [quotient_word] using hell

/-- The negative cusp uses the very x selected by the original parameter norm. -/
theorem exists_norm_lower {T : Type*} [CommGroup T]
    (phi : MulAut S) (psi : MulAut T) (e : T →* S)
    (f : ℕ) (hphi : orderOf phi = 3 * f) (hpsi : psi ^ f = 1)
    (he : ∀ t, e (psi t) = phi (e t))
    (u : S) (hu : orderOf u = 4) (hfu : phi u = u)
    (hcomm : ∀ t, Commute (e t) u) (z : T) (hz : psi z = z)
    (hez : e z = u ^ 2)
    (hnorm : ∀ y : T, psi y = y → ∃ x : T, FiniteTorusNormR3.normProduct psi f x = y)
    (alpha : cyclotomicClosureˣ)
    (halpha : ((alpha : cyclotomicClosure) : ℂ) ^ (3 * f) = -1) :
    ∃ x : T, FiniteTorusNormR3.normProduct psi f x = z ∧
      word phi (e x) ^ (3 * f) = SemidirectProduct.inl (u ^ 2) ∧
      CyclicNormCarrier.carrier (lower phi u) (word phi (e x)) ⊓ normal phi = lower phi u ∧
      normal phi ⊔ CyclicNormCarrier.carrier (lower phi u) (word phi (e x)) = ⊤ ∧
      Nat.card (CyclicNormCarrier.carrier (lower phi u) (word phi (e x))) = 4 * (3 * f) ∧
      Nonempty (Data phi u (e x) alpha) := by
  obtain ⟨x, hx, hp, _, _, hi, hcover, hcard⟩ :=
    exists_norm_carrier phi psi e f hphi hpsi he u hu hfu hcomm z hz hez hnorm
  refine ⟨x, hx, hp, hi, hcover, hcard, ?_⟩
  apply line_of_word_power phi u (e x) hu hfu (hcomm x) (3 * f) 2 hphi hp alpha
  simpa only [Complex.I_sq] using halpha

/-- For the seven positive-root characters the same faithful C4 line has alpha=1. -/
theorem positive_line (phi : MulAut S) (u : S) (hu : orderOf u = 4)
    (hfu : phi u = u) (f : ℕ) (hphi : orderOf phi = 3 * f) :
    Nonempty (Data phi u 1 1) := by
  have hw : word phi 1 = SemidirectProduct.inr (generatorAut phi) := rfl
  have hg : generatorAut phi ^ (3 * f) = 1 := by
    apply Subtype.ext
    change phi ^ (3 * f) = 1
    rw [← hphi]
    exact pow_orderOf_eq_one phi
  have hp : word phi 1 ^ (3 * f) = SemidirectProduct.inl (u ^ 0) := by
    rw [hw, ← map_pow, hg, map_one, pow_zero, map_one]
  apply line_of_word_power phi u 1 hu hfu (Commute.one_left u) (3 * f) 0 hphi hp 1
  simp

#check exists_fourth_line
#check exists_norm_lower
#check positive_line
end Feit.TrialityUnipotentC4LineR32
