import Feit.G2OriginalScalarMatchedPairR28
import Feit.G2PrincipalParityResponseR28
import Feit.CyclotomicComplexAutomorphismR25

/-! The two rational parity cases use the literal pure outer complement.
An even root exponent makes the SAME chosen normalization rational. Its
coefficient return is therefore trivial for every coefficient automorphism,
without a zeta3-fixing premise. The accepted common-return constructor then
retains the prescribed original character and full inertia. -/
noncomputable section
namespace Feit.G2OriginalRationalTwoMatchedPairR28
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open G2OriginalPrincipalUpperR28 G2PrincipalParityResponseR28
open G2PrincipalNormalizedMultiplicityR27 G2PrincipalMultiplicityCyclicExtensionR28
open CyclicAutomorphismAmbient G2OriginalScalarComplementR28

theorem chosenRoot_rational (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (b : Bool)
    (he : Even (rootExponent f b)) :
    ∃ c : ℚ, chosenRoot ((3 : ℚ) ^ f) b = (c : ℂ) := by
  obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
  rcases chosenRoot_eq_model_or_neg f hq b with h | h
  · rw [hk, pow_mul, modelRoot_square] at h
    exact ⟨3 ^ k, by simpa only [Rat.cast_pow, Rat.cast_ofNat] using h⟩
  · rw [hk, pow_mul, modelRoot_square] at h
    exact ⟨-(3 ^ k), by simpa only [Rat.cast_neg, Rat.cast_pow, Rat.cast_ofNat] using h⟩

theorem chosenRoot_fixed (f : ℕ) (hq : 1 < (3 : ℚ) ^ f) (b : Bool)
    (he : Even (rootExponent f b)) (delta : ℂ ≃+* ℂ) :
    delta (chosenRoot ((3 : ℚ) ^ f) b) = chosenRoot ((3 : ℚ) ^ f) b := by
  obtain ⟨c, hc⟩ := chosenRoot_rational f hq b he
  rw [hc]
  exact map_ratCast delta c

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (D : FlagGeometry sigma f hr) (hq : 1 < (3 : ℚ) ^ f)
  (R : PrimitiveRecognition sigma f hr D hq) (A : AutomorphismRecognition sigma f hr)

local notation "S" => fixed sigma (2 * f)
local notation "phi" => automorphism sigma (2 * f) hr

theorem returnLine_one (b : Bool) (he : Even (rootExponent f b)) (delta : ℂ ≃+* ℂ) :
    returnLine ((3 : ℚ) ^ f) hq phi f A.order b delta = 1 := by
  have hg : returnLine ((3 : ℚ) ^ f) hq phi f A.order b delta (generator phi) = 1 := by
    apply Units.ext
    rw [returnLine_generator, coefficientRatioUnit_value, chosenRoot_fixed f hq b he delta,
      div_self (chosenRoot_ne_zero _ hq b)]
    rfl
  apply MonoidHom.ext
  intro x
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (generator_spans phi x)
  simp only [map_zpow, hg, one_zpow, MonoidHom.one_apply]

theorem upper_fixed (b : Bool) (he : Even (rootExponent f b))
    (delta : ℂ ≃+* ℂ) (x : MulAut S) :
    delta (upperCharacter sigma f hr D hq A R b x) = upperCharacter sigma f hr D hq A R b x := by
  rw [upperCharacter_coefficient_return]
  have hline := returnLine_one sigma f hr hq A b he delta
  simp only [quotientReturn, MonoidHom.comp_apply, hline, MonoidHom.one_apply, Units.val_one, one_mul]

def ambientUpper (b : Bool) : Irr (Ambient phi) :=
  Irr.ofOrdinary ((upperCharacter sigma f hr D hq A R b).realization.pullbackOfEquiv A.equivalence)

theorem ambientUpper_value (b : Bool) (x : Ambient phi) :
    ambientUpper sigma f hr D hq R A b x = upperCharacter sigma f hr D hq A R b (A.equivalence x) :=
  congrFun (upperCharacter sigma f hr D hq A R b).realization_character _

theorem ambientUpper_inl (b : Bool) (g : S) :
    ambientUpper sigma f hr D hq R A b (SemidirectProduct.inl g) = R.character (.inr b) g := by
  rw [ambientUpper_value, A.normal_value]
  exact upperCharacter_inner sigma f hr D hq A R b g

theorem ambientUpper_galois_fixed (b : Bool) (he : Even (rootExponent f b))
    (hBA : BrauerRealisationInput (Ambient phi))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    Irr.galoisConjugate hBA tau (ambientUpper sigma f hr D hq R A b) =
      ambientUpper sigma f hr D hq R A b := by
  obtain ⟨delta, hagree⟩ := CyclotomicComplexAutomorphismR25.exists_extension tau
  ext x
  rw [Irr.galoisConjugate_apply, ← hagree, Irr.closureValue_coe, ambientUpper_value]
  exact upper_fixed sigma f hr D hq R A b he delta _

include A in
theorem two_inertia (b : Bool) : characterStabilizer (R.character (.inr b)) = ⊤ := by
  apply top_unique
  intro x _ g
  exact two_character_automorphism_fixed sigma f hr D hq A R b x g

def rational_realization (b : Bool) (he : Even (rootExponent f b))
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput (outer phi)) :
    CyclotomicMatchedPairRealization S (R.character (.inr b)).realization
      (characterStabilizer (R.character (.inr b))) :=
  G2OriginalScalarMatchedPairR28.realizationOfFixed phi (R.character (.inr b))
    (ambientUpper sigma f hr D hq R A b) (ambientUpper_inl sigma f hr D hq R A b)
    (equal_geometry sigma f hr A) (G2OriginalFaithfulAmbientR28.centralizer_eq_bot sigma f hr A)
    hBA hBH (ambientUpper_galois_fixed sigma f hr D hq R A b he hBA) _
    ((G2OriginalFaithfulAmbientR28.action_image sigma f hr A).trans
      (two_inertia sigma f hr D hq R A b).symm)

theorem rational_lower_field (b : Bool) (he : Even (rootExponent f b))
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput (outer phi)) :
    (rational_realization sigma f hr D hq R A b he hBA hBH).pair.alpha.field = ⊥ :=
  G2OriginalScalarMatchedPairR28.trivialCharacter_field

def even_true_realization (hf : Even f)
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput (outer phi)) :
    CyclotomicMatchedPairRealization S (R.character (.inr true)).realization
      (characterStabilizer (R.character (.inr true))) :=
  rational_realization sigma f hr D hq R A true (by simpa only [rootExponent, if_true] using hf) hBA hBH

def odd_false_realization (hf : Odd f)
    (hBA : BrauerRealisationInput (Ambient phi)) (hBH : BrauerRealisationInput (outer phi)) :
    CyclotomicMatchedPairRealization S (R.character (.inr false)).realization
      (characterStabilizer (R.character (.inr false))) := by
  have he : Even (rootExponent f false) := by
    obtain ⟨k, hk⟩ := hf
    apply even_iff_exists_two_mul.mpr
    refine ⟨k + 1, ?_⟩
    simp only [rootExponent, Bool.false_eq_true, if_false]
    omega
  exact rational_realization sigma f hr D hq R A false he hBA hBH

end Feit.G2OriginalRationalTwoMatchedPairR28
