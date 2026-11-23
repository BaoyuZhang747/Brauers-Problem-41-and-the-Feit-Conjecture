import Feit.OddDualityTheorem
import Feit.SourceInvolutionRestriction

/-! The rational middle character in `abelian_two_detector.tex`, lines 6--8
and 26--27. A prescribed real extension across the actual odd cyclic middle
quotient is the unique real extension supplied by the checked odd-duality
theorem with identity duality. Its rationality is derived from the original
rho's rationality, rather than supplied as a new source premise. -/

noncomputable section
namespace Feit.Irr

theorem real_values_of_rational {G : Type*} [Group G] (ρ : Irr G)
    (hρ : ρ.field = ⊥) (g : G) : star (ρ g) = ρ g := by
  have hg : ρ g ∈ (⊥ : IntermediateField ℚ ℂ) := hρ ▸ mem_characterField ρ g
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hg
  rw [← hq]
  simp

end Feit.Irr

namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
  (ρ : Irr N) (α : CharacterExtensions N ρ)

theorem field_eq_of_real_odd_extension
    (hodd : Odd (Nat.card (A ⧸ N))) (hA : BrauerRealisationInput A)
    (hρreal : ∀ n : N, star (ρ n) = ρ n)
    (hαreal : ∀ a : A, star (α a) = α a) : α.val.field = ρ.field := by
  have hinv (a : A) (n : N) : ρ (conjugationAction N a n) = ρ n := by
    rw [← α.property (conjugationAction N a n), ← α.property n]
    exact α.val.apply_conj n a
  obtain ⟨β, _, hfield, hunique⟩ := unique_real_extension N ρ hodd hA hinv hρreal
  rw [hunique α hαreal]
  exact hfield

theorem rational_of_real_odd_extension
    (hodd : Odd (Nat.card (A ⧸ N))) (hA : BrauerRealisationInput A)
    (hrational : ρ.field = ⊥)
    (hαreal : ∀ a : A, star (α a) = α a) : α.val.field = ⊥ :=
  (field_eq_of_real_odd_extension N ρ α hodd hA
    (ρ.real_values_of_rational hrational) hαreal).trans hrational

end Feit.CharacterExtensions

namespace Feit.AbelianTwoSemidirectGeometry

variable {N O P : Type*} [Group N] [Group O] [Group P]
  [Finite N] [Finite O] [Finite P] [IsCyclic O]
  (φ : O × P →* MulAut N) (ρ : Irr N) (α : Irr (middleL φ))

def middleExtensionOfNormalValues
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) :
    CharacterExtensions ((normalN φ).subgroupOf (middleL φ))
      (CharacterExtensions.normalCharacter (normalN φ) (bottomCharacter φ ρ)
        (middleL φ) (normalN_le_middleL φ)) :=
  ⟨α, fun n => by
    rw [CharacterExtensions.normalCharacter_apply]
    exact hαρ (Subgroup.subgroupOfEquivOfLe (normalN_le_middleL φ) n)⟩

theorem middle_field_eq_of_real
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL φ))
    (hρreal : ∀ n : N, star (ρ n) = ρ n)
    (hαreal : ∀ a : middleL φ, star (α a) = α a)
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) :
    α.field = ρ.field := by
  have he := CharacterExtensions.field_eq_of_real_odd_extension
    ((normalN φ).subgroupOf (middleL φ))
    (CharacterExtensions.normalCharacter (normalN φ) (bottomCharacter φ ρ)
      (middleL φ) (normalN_le_middleL φ))
    (middleExtensionOfNormalValues φ ρ α hαρ) (middleQuotient_odd φ hO) hL
    (fun n => by
      rw [CharacterExtensions.normalCharacter_apply, bottomCharacter_apply]
      exact hρreal _) hαreal
  simpa only [middleExtensionOfNormalValues, CharacterExtensions.normalCharacter_field,
    bottomCharacter_field] using he

theorem middle_rational_of_real
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL φ))
    (hrational : ρ.field = ⊥)
    (hαreal : ∀ a : middleL φ, star (α a) = α a)
    (hαρ : ∀ n : normalN φ,
      α ⟨n.val, normalN_le_middleL φ n.property⟩ = bottomCharacter φ ρ n) :
    α.field = ⊥ :=
  (middle_field_eq_of_real φ ρ α hO hL (ρ.real_values_of_rational hrational)
    hαreal hαρ).trans hrational

end Feit.AbelianTwoSemidirectGeometry
