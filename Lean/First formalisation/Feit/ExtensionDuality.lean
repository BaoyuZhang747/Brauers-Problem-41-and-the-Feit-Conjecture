import Feit.ExtensionGaloisActions
import Feit.OddAffineTorsor

/-!
# Duality on the actual extension fiber

Neither the group automorphism nor conjugation alone is assumed to preserve
the extension fiber. Their composite does preserve it under the manuscript's
duality equation. Its affine inversion and coefficient commutation are derived.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

def subgroupAut (j : MulAut A) (hj : N.map j.toMonoidHom = N) : MulAut N :=
  (j.subgroupMap N).trans (MulEquiv.subgroupCongr hj)

@[simp] theorem subgroupAut_coe (j : MulAut A) (hj : N.map j.toMonoidHom = N) (n : N) :
    (subgroupAut N j hj n : A) = j n := rfl

def duality (h : BrauerRealisationInput A) (j : MulAut A)
    (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (X : CharacterExtensions N θ) : CharacterExtensions N θ :=
  ⟨Irr.galoisConjugate h closureConjugation (Irr.domainConjugate j X.val), fun n => by
    rw [Irr.galoisConjugate_apply, Irr.closureValue_domainConjugate,
      closureConjugation_coe, Irr.closureValue_coe]
    change star (X (j n)) = θ n
    rw [← subgroupAut_coe N j hj n, X.property, hθ, star_star]⟩

@[simp] theorem duality_apply (h : BrauerRealisationInput A) (j : MulAut A)
    (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (X : CharacterExtensions N θ) (a : A) :
    duality N θ h j hj hθ X a = star (X (j a)) := by
  change Irr.galoisConjugate h closureConjugation (Irr.domainConjugate j X.val) a = _
  simp

theorem duality_smul (h : BrauerRealisationInput A) (j : MulAut A)
    (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a)
    (ℓ : A ⧸ N →* ℂˣ) (X : CharacterExtensions N θ) :
    duality N θ h j hj hθ (ℓ • X) = ℓ⁻¹ • duality N θ h j hj hθ X := by
  apply ext N θ
  intro a
  rw [duality_apply, smul_apply, hquot, star_mul, smul_apply, duality_apply]
  have hc := congrArg (fun t : A ⧸ N →* ℂˣ => (t (QuotientGroup.mk' N a) : ℂ))
    (LinearCharacterGalois.conjugation_eq_inv ℓ)
  have hc' : star (ℓ (QuotientGroup.mk' N a) : ℂ) =
      (ℓ⁻¹ (QuotientGroup.mk' N a) : ℂ) := by simpa using hc
  rw [hc']
  exact mul_comm _ _

theorem duality_fixed_iff (h : BrauerRealisationInput A) (j : MulAut A)
    (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (X : CharacterExtensions N θ) :
    duality N θ h j hj hθ X = X ↔ ∀ a : A, X (j a) = star (X a) := by
  constructor
  · intro hx a
    have he := congrArg (fun Y : CharacterExtensions N θ => Y a) hx
    rw [duality_apply] at he
    simpa using congrArg star he
  · intro hx
    apply ext N θ
    intro a
    rw [duality_apply, hx, star_star]

theorem duality_commute_galois (h : BrauerRealisationInput A) (j : MulAut A)
    (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure θ.field σ) :
    Function.Commute (duality N θ h j hj hθ) (galois N θ h σ hσ) := by
  intro X
  apply Subtype.ext
  change Irr.galoisConjugate h closureConjugation
      (Irr.domainConjugate j (Irr.galoisConjugate h σ X.val)) =
    Irr.galoisConjugate h σ
      (Irr.galoisConjugate h closureConjugation (Irr.domainConjugate j X.val))
  rw [← Irr.galoisConjugate_domainConjugate]
  exact Irr.galoisConjugate_commute h closureConjugation σ _

end Feit.CharacterExtensions
