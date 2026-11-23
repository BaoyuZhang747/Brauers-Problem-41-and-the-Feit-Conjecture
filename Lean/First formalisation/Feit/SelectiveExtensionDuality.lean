import Feit.OddDualityAssembly

/-!
# Selective coefficient duality on actual extension characters

This is the actual fiber operation of `exc:selective-odd-extension`.
The prescribed coefficient involution need only invert roots whose order
divides the quotient order. No global complex-conjugation identification is used.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

def selectiveDuality (h : BrauerRealisationInput A)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hτ : Function.Involutive τ)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ.closureValue (subgroupAut N j hj n) = τ (θ.closureValue n))
    (X : CharacterExtensions N θ) : CharacterExtensions N θ :=
  ⟨Irr.galoisConjugate h τ (Irr.domainConjugate j X.val), fun n => by
    rw [Irr.galoisConjugate_apply, Irr.closureValue_domainConjugate,
      ← subgroupAut_coe N j hj n, restriction_closureValue, hθ, hτ, Irr.closureValue_coe]⟩

@[simp] theorem selectiveDuality_apply (h : BrauerRealisationInput A)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hτ : Function.Involutive τ)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ.closureValue (subgroupAut N j hj n) = τ (θ.closureValue n))
    (X : CharacterExtensions N θ) (a : A) :
    selectiveDuality N θ h τ hτ j hj hθ X a = (τ (X.val.closureValue (j a)) : ℂ) := by
  change Irr.galoisConjugate h τ (Irr.domainConjugate j X.val) a = _
  simp

theorem coefficient_line_eq_inv_of_roots
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hroots : ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → τ z = z⁻¹)
    (ℓ : A ⧸ N →* ℂˣ) : LinearCharacterGalois.coefficient τ ℓ = ℓ⁻¹ := by
  apply MonoidHom.ext
  intro q
  apply Units.ext
  rw [LinearCharacterGalois.coefficient_coe]
  have hp : (LinearCharacterGalois.closure ℓ q : cyclotomicClosure) ^ Nat.card (A ⧸ N) = 1 := by
    have hu : (LinearCharacterGalois.closure ℓ q) ^ Nat.card (A ⧸ N) = 1 := by
      rw [← map_pow, pow_card_eq_one', map_one]
    exact congrArg (fun u : cyclotomicClosureˣ => (u : cyclotomicClosure)) hu
  rw [hroots _ hp]
  simp

theorem selectiveDuality_smul (h : BrauerRealisationInput A)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hτ : Function.Involutive τ)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ.closureValue (subgroupAut N j hj n) = τ (θ.closureValue n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a)
    (hroots : ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → τ z = z⁻¹)
    (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) :
    selectiveDuality N θ h τ hτ j hj hθ (ℓ • X) =
      ℓ⁻¹ • selectiveDuality N θ h τ hτ j hj hθ X := by
  have hc (a : A) : (ℓ • X).val.closureValue a =
      (LinearCharacterGalois.closure ℓ (QuotientGroup.mk' N a) : cyclotomicClosure) *
        X.val.closureValue a := by
    apply Subtype.ext
    simp only [Irr.closureValue_coe, IntermediateField.coe_mul,
      LinearCharacterGalois.closure_coe]
    exact smul_apply N θ ℓ X a
  have hi := coefficient_line_eq_inv_of_roots N τ hroots ℓ
  apply ext N θ
  intro a
  rw [selectiveDuality_apply, hc, hquot, map_mul, smul_apply, selectiveDuality_apply]
  have he := congrArg (fun t : A ⧸ N →* ℂˣ => (t (QuotientGroup.mk' N a) : ℂ)) hi
  rw [← he]
  rfl

theorem selectiveDuality_commute_galois (h : BrauerRealisationInput A)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hτ : Function.Involutive τ)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ.closureValue (subgroupAut N j hj n) = τ (θ.closureValue n))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) :
    Function.Commute (selectiveDuality N θ h τ hτ j hj hθ) (galois N θ h σ hσ) := by
  intro X
  apply Subtype.ext
  change Irr.galoisConjugate h τ
      (Irr.domainConjugate j (Irr.galoisConjugate h σ X.val)) =
    Irr.galoisConjugate h σ (Irr.galoisConjugate h τ (Irr.domainConjugate j X.val))
  rw [← Irr.galoisConjugate_domainConjugate]
  exact Irr.galoisConjugate_commute h τ σ _

end Feit.CharacterExtensions
