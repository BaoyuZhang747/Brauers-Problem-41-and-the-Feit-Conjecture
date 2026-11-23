import Feit.CharacterExtensionPreimage
import Feit.CyclicCharacterJoining

/-!
# Simultaneous restriction of genuine cyclic extensions

Local extensions on the full preimages of complementary quotient factors can
be prescribed simultaneously. Their actual quotient-line differences are
joined, then used to twist one genuine global extension.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  [IsCyclic (A ⧸ N)] (θ : Irr N)

abbrev OnPreimage (E : Subgroup (A ⧸ N)) :=
  CharacterExtensions (N.subgroupOf (quotientPreimage N E))
    (normalCharacter N θ (quotientPreimage N E) (le_quotientPreimage N E))

def restrictionToPreimage (E : Subgroup (A ⧸ N)) (X : CharacterExtensions N θ) :
    OnPreimage N θ E :=
  restriction N θ (quotientPreimage N E) (le_quotientPreimage N E) X

@[simp] theorem restrictionToPreimage_apply (E : Subgroup (A ⧸ N))
    (X : CharacterExtensions N θ) (a : quotientPreimage N E) :
    restrictionToPreimage N θ E X a = X (a : A) := restriction_apply _ _ _ _ _ _

/-- Two actual local extensions can be matched by one global quotient twist. -/
theorem exists_twist_restrictions (E₁ E₂ : Subgroup (A ⧸ N))
    (hcomp : E₁.IsComplement' E₂) (X : CharacterExtensions N θ)
    (Y₁ : OnPreimage N θ E₁) (Y₂ : OnPreimage N θ E₂) :
    ∃ ℓ : A ⧸ N →* ℂˣ,
      restrictionToPreimage N θ E₁ (ℓ • X) = Y₁ ∧
      restrictionToPreimage N θ E₂ (ℓ • X) = Y₂ := by
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  obtain ⟨t₁, ht₁, _⟩ := existsUnique_twist _ _ (restrictionToPreimage N θ E₁ X) Y₁
  obtain ⟨t₂, ht₂, _⟩ := existsUnique_twist _ _ (restrictionToPreimage N θ E₂ X) Y₂
  let e₁ := preimageQuotientEquiv N E₁
  let e₂ := preimageQuotientEquiv N E₂
  let b₁ := t₁.comp e₁.symm.toMonoidHom
  let b₂ := t₂.comp e₂.symm.toMonoidHom
  let ℓ := CyclicCharacterJoining.join E₁ E₂ hcomp b₁ b₂
  have hl₁ : ℓ.comp (quotientInclusion N (quotientPreimage N E₁)) = t₁ := by
    apply MonoidHom.ext
    intro q
    change ℓ (quotientInclusion N (quotientPreimage N E₁) q) = t₁ q
    rw [← preimageQuotientEquiv_coe]
    change CyclicCharacterJoining.join E₁ E₂ hcomp b₁ b₂ (e₁ q : A ⧸ N) = t₁ q
    rw [CyclicCharacterJoining.join_left]
    exact congrArg t₁ (e₁.symm_apply_apply q)
  have hl₂ : ℓ.comp (quotientInclusion N (quotientPreimage N E₂)) = t₂ := by
    apply MonoidHom.ext
    intro q
    change ℓ (quotientInclusion N (quotientPreimage N E₂) q) = t₂ q
    rw [← preimageQuotientEquiv_coe]
    change CyclicCharacterJoining.join E₁ E₂ hcomp b₁ b₂ (e₂ q : A ⧸ N) = t₂ q
    rw [CyclicCharacterJoining.join_right]
    exact congrArg t₂ (e₂.symm_apply_apply q)
  refine ⟨ℓ, ?_, ?_⟩
  · change restriction N θ _ _ (ℓ • X) = Y₁
    rw [restriction_smul, hl₁]
    exact ht₁
  · change restriction N θ _ _ (ℓ • X) = Y₂
    rw [restriction_smul, hl₂]
    exact ht₂

/-- Cyclic invariance supplies a global extension with both prescribed local restrictions. -/
theorem simultaneous_restriction_surjective (E₁ E₂ : Subgroup (A ⧸ N))
    (hcomp : E₁.IsComplement' E₂)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (Y₁ : OnPreimage N θ E₁) (Y₂ : OnPreimage N θ E₂) :
    ∃ X : CharacterExtensions N θ,
      restrictionToPreimage N θ E₁ X = Y₁ ∧ restrictionToPreimage N θ E₂ X = Y₂ := by
  obtain ⟨X⟩ := CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv
  obtain ⟨ℓ, h₁, h₂⟩ := exists_twist_restrictions N θ E₁ E₂ hcomp X Y₁ Y₂
  exact ⟨ℓ • X, h₁, h₂⟩

end Feit.CharacterExtensions
