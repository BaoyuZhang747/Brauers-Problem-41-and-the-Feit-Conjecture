import Feit.SourceAbelianTwoPrescribedExtension
import Feit.SourceAbelianTwoCharacterCoordinates

/-! The source's real middle character on the literal external group N
semidirect O. Its existence, uniqueness and ambient extendibility follow
from the assumed extension of rho; subgroup-coordinate transport preserves
the exact ordinary character values and field. -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

variable {N O P : Type} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

def externalMiddleCharacter (β : Irr (middleL φ)) : Irr (N ⋊[oddAction φ] O) :=
  Irr.ofOrdinary (β.realization.pullbackOfEquiv (middleEquiv φ))

@[simp] theorem externalMiddleCharacter_apply (β : Irr (middleL φ))
    (a : N ⋊[oddAction φ] O) : externalMiddleCharacter φ β a = β (middleEquiv φ a) :=
  congrFun β.realization_character (middleEquiv φ a)

@[simp] theorem middleCharacter_external (β : Irr (middleL φ)) :
    middleCharacter φ (externalMiddleCharacter φ β) = β := by
  apply Irr.ext
  intro a
  simp only [middleCharacter_apply, externalMiddleCharacter_apply, MulEquiv.apply_symm_apply]

variable [Finite N] [Finite O] [Finite P] [IsCyclic O] [IsMulCommutative P]
  (ρ : Irr N)

theorem exists_unique_real_external_middle
    (hExtendible : Nonempty (CharacterExtensions (normalN φ) (bottomCharacter φ ρ)))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL φ))
    (hrational : ρ.field = ⊥) :
    ∃ α : Irr (N ⋊[oddAction φ] O),
      (∀ a, star (α a) = α a) ∧
      (∀ n : N, α (SemidirectProduct.inl n) = ρ n) ∧
      Nonempty (CharacterExtensions (middleL φ) (middleCharacter φ α)) ∧
      ∀ β : Irr (N ⋊[oddAction φ] O), (∀ a, star (β a) = β a) →
        (∀ n : N, β (SemidirectProduct.inl n) = ρ n) → β = α := by
  let X₀ := Classical.choice hExtendible
  obtain ⟨β, hreal, _, hnormal, hext, huniq⟩ :=
    exists_unique_real_middle_with_extension φ ρ X₀ hO hL hrational
  refine ⟨externalMiddleCharacter φ β, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa only [externalMiddleCharacter_apply] using hreal (middleEquiv φ a)
  · intro n
    rw [externalMiddleCharacter_apply]
    have he : middleEquiv φ (SemidirectProduct.inl n) =
        ⟨(normalEquiv φ n).val, normalN_le_middleL φ (normalEquiv φ n).property⟩ :=
      Subtype.ext rfl
    rw [he]
    simpa only [bottomCharacter_apply, MulEquiv.symm_apply_apply] using
      hnormal (normalEquiv φ n)
  · simpa only [middleCharacter_external] using hext
  · intro γ hγreal hγnormal
    have he : middleCharacter φ γ = β := huniq (middleCharacter φ γ)
      (fun a => by simpa only [middleCharacter_apply] using hγreal ((middleEquiv φ).symm a))
      (middleCharacter_normalValues φ ρ γ hγnormal)
    apply Irr.ext
    intro a
    have hh := congrArg (fun χ : Irr (middleL φ) => χ (middleEquiv φ a)) he
    simpa only [middleCharacter_apply, MulEquiv.symm_apply_apply,
      externalMiddleCharacter_apply] using hh

end Feit.AbelianTwoSemidirectGeometry
