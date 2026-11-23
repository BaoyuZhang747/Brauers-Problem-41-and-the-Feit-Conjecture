import Feit.E8CubicOriginalPhaseR51

/-! Reduce the phase to its three residue classes by an admissible quotient
line. Only z^(3*(j/3)) is used as a twisting value; its order divides M.
The possibly order-3M phase z^j itself is never treated as a quotient line.
The SAME residual b survives the normalization. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPhaseReductionR51
open CyclicNormExtensionReturns E8CubicOriginalPhaseR51 CyclotomicKummerCocycle

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)

theorem original_return_inverse_twist
    (l : A ⧸ N →* ℂˣ) (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    returnLine N theta (l⁻¹ • X) K hK htheta hA sigma =
      LinearCharacterGalois.coefficient sigma.val l⁻¹ *
        returnLine N theta X K hK htheta hA sigma * l := by
  let : Nonempty (CharacterExtensions N theta) := ⟨X⟩
  change CharacterExtensions.galois N theta hA sigma.val
    (ExtensionGaloisCocycleAction.fixes_theta N theta K hK htheta sigma) (l⁻¹ • X) /ₛ
      (l⁻¹ • X) = _
  rw [CharacterExtensions.galois_smul, sdiv_smul_eq_sdiv_div,
    smul_sdiv_assoc, div_eq_mul_inv]
  apply MonoidHom.ext
  intro q
  change LinearCharacterGalois.coefficient sigma.val l⁻¹ q *
      returnLine N theta X K hK htheta hA sigma q * (l q)⁻¹⁻¹ =
    LinearCharacterGalois.coefficient sigma.val l⁻¹ q *
      returnLine N theta X K hK htheta hA sigma q * l q
  rw [inv_inv]

theorem original_scalar_inverse_twist
    (g : A) (l : A ⧸ N →* ℂˣ)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup) :
    scalarReturn N theta (l⁻¹ • X) K hK htheta hA g sigma =
      (ratio (LinearCharacterGalois.closure l (QuotientGroup.mk' N g)) sigma.val)⁻¹ *
        scalarReturn N theta X K hK htheta hA g sigma := by
  have hclosure : LinearCharacterGalois.closure l⁻¹ (QuotientGroup.mk' N g) =
      (LinearCharacterGalois.closure l (QuotientGroup.mk' N g))⁻¹ := by
    apply Units.ext
    apply Subtype.ext
    simp only [LinearCharacterGalois.closure_coe, MonoidHom.inv_apply,
      Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
  apply Units.ext
  apply Subtype.ext
  simp only [scalarReturn, LinearCharacterGalois.closure_coe,
    original_return_inverse_twist N theta X K hK htheta hA,
    MonoidHom.mul_apply, Units.val_mul, LinearCharacterGalois.coefficient_coe,
    hclosure, Units.val_inv_eq_inv_val, map_inv₀, ratio_val,
    IntermediateField.coe_mul, IntermediateField.coe_inv, IntermediateField.coe_div,
    LinearCharacterGalois.closure_coe, inv_div, div_eq_mul_inv,
    mul_inv_rev, inv_inv, mul_assoc, mul_comm, mul_left_comm]

/-- One legal quotient twist reduces the exponent j modulo three, keeping
both the original extension fibre and the SAME residual character b. -/
theorem exists_original_three_phase_twist
    (g : A) (hg : ∀ q : A ⧸ N, q ∈ Subgroup.zpowers (QuotientGroup.mk' N g))
    (M : ℕ) (hM : M ∣ Nat.card (A ⧸ N))
    (z : cyclotomicClosureˣ) (hz : z ^ (3 * M) = 1)
    (j : ℕ) (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : ∀ sigma, scalarReturn N theta X K hK htheta hA g sigma =
      ratio (z ^ j) sigma.val * b sigma) :
    ∃ l : A ⧸ N →* ℂˣ, ∃ j0 : Fin 3,
      j0.val = j % 3 ∧
      ∀ sigma, scalarReturn N theta (l⁻¹ • X) K hK htheta hA g sigma =
        ratio (z ^ j0.val) sigma.val * b sigma := by
  let c : cyclotomicClosureˣ := z ^ (3 * (j / 3))
  have hcM : c ^ M = 1 := by
    calc
      c ^ M = (z ^ (3 * M)) ^ (j / 3) := by
        dsimp [c]
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = 1 := by rw [hz, one_pow]
  have hc : c ^ Nat.card (A ⧸ N) = 1 := by
    obtain ⟨k, hk⟩ := hM
    rw [hk, pow_mul, hcM, one_pow]
  let cC : ℂˣ := Units.map cyclotomicClosure.subtype.toMonoidHom c
  have hcC : cC ^ Nat.card (A ⧸ N) = 1 := by
    change (Units.map cyclotomicClosure.subtype.toMonoidHom c) ^ Nat.card (A ⧸ N) = 1
    rw [← map_pow, hc, map_one]
  let l : A ⧸ N →* ℂˣ := monoidHomOfForallMemZpowers hg (by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    exact orderOf_dvd_of_pow_eq_one hcC)
  have hl : l (QuotientGroup.mk' N g) = cC := monoidHomOfForallMemZpowers_apply_gen hg _
  have hlclosure : LinearCharacterGalois.closure l (QuotientGroup.mk' N g) = c := by
    apply Units.ext
    apply Subtype.ext
    rw [LinearCharacterGalois.closure_coe, hl]
    rfl
  have hj : j = 3 * (j / 3) + j % 3 := by omega
  have hsplit : z ^ j = c * z ^ (j % 3) := by
    conv_lhs => rw [hj, pow_add]
  refine ⟨l, ⟨j % 3, Nat.mod_lt j (by decide)⟩, rfl, ?_⟩
  intro sigma
  have hratio : ratio (z ^ j) sigma.val = ratio c sigma.val * ratio (z ^ (j % 3)) sigma.val := by
    rw [hsplit]
    simp only [ratio, map_mul, mul_div_mul_comm]
  rw [original_scalar_inverse_twist N theta X K hK htheta hA,
    hlclosure, hfactor, hratio]
  simp only [mul_assoc, inv_mul_cancel_left]

end Feit.E8CubicOriginalPhaseReductionR51
