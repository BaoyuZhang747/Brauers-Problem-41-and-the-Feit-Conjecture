import Feit.G2FixedSixModelR26
import Feit.FaithfulCyclicCharacterExtensionR12

/-! A faithful line on the same constructed order-six subgroup, with the
prescribed transvection/Frobenius values and their exact rational field. -/

noncomputable section
namespace Feit.G2FixedSixCharacterR26
open G2F8CoefficientActionR26 G2FixedSixModelR26 CyclicComplexPairingR3

theorem c2_card : Nat.card C2 = 2 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem c3_card : Nat.card C3 = 3 := by
  simp [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem c2_generated (a : C2) : a ∈ Subgroup.zpowers (Multiplicative.ofAdd 1) :=
  mem_zpowers_of_prime_card c2_card (by decide)

theorem c3_generated (a : C3) : a ∈ Subgroup.zpowers (Multiplicative.ofAdd 1) :=
  mem_zpowers_of_prime_card c3_card (by decide)

def epsilon : C2 →* ℂˣ := primitiveCharacter (Multiplicative.ofAdd 1) c2_generated
def psi : C3 →* ℂˣ := primitiveCharacter (Multiplicative.ofAdd 1) c3_generated
def zeta3 : ℂˣ := complexRoot 3

theorem zeta3_primitive : IsPrimitiveRoot (zeta3 : ℂ) 3 :=
  IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 3 (by decide))

theorem epsilon_injective : Function.Injective epsilon :=
  primitiveCharacter_injective _ c2_generated

theorem psi_injective : Function.Injective psi :=
  primitiveCharacter_injective _ c3_generated

theorem epsilon_generator : (epsilon (Multiplicative.ofAdd 1) : ℂ) = -1 := by
  have hp : IsPrimitiveRoot (complexRoot 2 : ℂ) 2 :=
    IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive 2 (by decide))
  simpa only [epsilon, primitiveCharacter_generator, c2_card] using
    hp.eq_neg_one_of_two_right

theorem psi_generator : psi (Multiplicative.ofAdd 1) = zeta3 := by
  simp only [psi, primitiveCharacter_generator, c3_card, zeta3]

def productLine : C2 × C3 →* ℂˣ := epsilon.coprod psi

theorem productLine_injective : Function.Injective productLine := by
  apply (injective_iff_map_eq_one productLine).mpr
  rintro ⟨a, b⟩ h
  change epsilon a * psi b = 1 at h
  have ha : a ^ 2 = 1 := by simpa only [c2_card] using (pow_card_eq_one' (x := a))
  have hb : b ^ 3 = 1 := by simpa only [c3_card] using (pow_card_eq_one' (x := b))
  have hx2 : epsilon a ^ 2 = 1 := by rw [← map_pow, ha, map_one]
  have hy3 : psi b ^ 3 = 1 := by rw [← map_pow, hb, map_one]
  have hx3 := congrArg (fun u : ℂˣ => u ^ 3) h
  simp only [mul_pow, hy3, mul_one, one_pow] at hx3
  have hx : epsilon a = 1 := by
    calc
      epsilon a = epsilon a ^ 3 := by rw [pow_succ, hx2, one_mul]
      _ = 1 := hx3
  have hy : psi b = 1 := by simpa only [hx, one_mul] using h
  exact Prod.ext (epsilon_injective (hx.trans (map_one epsilon).symm))
    (psi_injective (hy.trans (map_one psi).symm))

theorem productLine_field :
    characterField (fun a => (productLine a : ℂ)) = cyclotomicField 3 := by
  have hp : characterField (fun b => (psi b : ℂ)) = cyclotomicField 3 := by
    simpa only [c3_card] using FaithfulCyclicCharacterExtensionR12.faithful_field
      psi psi_injective
  have he : characterField (fun a => (epsilon a : ℂ)) ≤ cyclotomicField 3 := by
    apply characterField_le_iff.mpr
    intro a
    rcases CyclicCarrierValueField.sign_of_exponent_two epsilon
      (fun a => by simpa only [c2_card] using (pow_card_eq_one' (x := a))) a with h | h
    · rw [h]; exact one_mem _
    · rw [h]; exact neg_mem (one_mem _)
  rw [productLine, CyclicCarrierValueField.coprod_field, hp]
  exact sup_eq_right.mpr he

def vInRange : productEmbedding.range :=
  ⟨v, ⟨(Multiplicative.ofAdd 1, 1), productEmbedding_left_generator⟩⟩

def zInRange : productEmbedding.range :=
  ⟨z, ⟨(1, Multiplicative.ofAdd 1), productEmbedding_right_generator⟩⟩

theorem vInRange_val : (vInRange : Ambient) = v := rfl
theorem zInRange_val : (zInRange : Ambient) = z := rfl

theorem productEquiv_left_generator :
    productEquiv (Multiplicative.ofAdd 1, 1) = vInRange :=
  Subtype.ext productEmbedding_left_generator

theorem productEquiv_right_generator :
    productEquiv (1, Multiplicative.ofAdd 1) = zInRange :=
  Subtype.ext productEmbedding_right_generator

def lambda : productEmbedding.range →* ℂˣ :=
  productLine.comp productEquiv.symm.toMonoidHom

theorem lambda_injective : Function.Injective lambda :=
  productLine_injective.comp productEquiv.symm.injective

theorem lambda_v : (lambda vInRange : ℂ) = -1 := by
  rw [← productEquiv_left_generator]
  change (productLine (productEquiv.symm (productEquiv
    (Multiplicative.ofAdd 1, 1))) : ℂ) = -1
  rw [MulEquiv.symm_apply_apply]
  simpa only [productLine,
    MonoidHom.coprod_apply, map_one, mul_one] using epsilon_generator

theorem lambda_z : lambda zInRange = zeta3 := by
  rw [← productEquiv_right_generator]
  change productLine (productEquiv.symm (productEquiv
    (1, Multiplicative.ofAdd 1))) = zeta3
  rw [MulEquiv.symm_apply_apply]
  simpa only [productLine,
    MonoidHom.coprod_apply, map_one, one_mul] using psi_generator

theorem lambda_field :
    characterField (fun a => (lambda a : ℂ)) = cyclotomicField 3 := by
  exact (characterField_comp_eq_of_surjective
    (fun a => (productLine a : ℂ)) productEquiv.symm productEquiv.symm.surjective).trans
    productLine_field

theorem lambda_field_adjoin : characterField (fun a => (lambda a : ℂ)) =
    IntermediateField.adjoin ℚ {(zeta3 : ℂ)} :=
  lambda_field.trans (cyclotomicField_eq_adjoin_primitiveRoot (by decide) zeta3_primitive)

end Feit.G2FixedSixCharacterR26
