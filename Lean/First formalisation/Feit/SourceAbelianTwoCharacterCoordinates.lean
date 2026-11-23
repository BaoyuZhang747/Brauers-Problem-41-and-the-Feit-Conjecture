import Feit.SourceInvolutionRestriction
import Feit.OrdinaryCharacterAction

/-! Original-N ordinary characters and their actual semidirect subgroup
coordinates. These maps preserve values and fields, and derive the subgroup
stability/invariance used by the detector from the literal source action. -/

noncomputable section
namespace Feit.AbelianTwoSemidirectGeometry

open SemidirectProduct OrdinaryCharacterAction

variable {N O P : Type} [Group N] [Group O] [Group P]
  (φ : O × P →* MulAut N)

theorem bottomCharacter_injective : Function.Injective (bottomCharacter φ) := by
  intro ρ τ h
  apply Irr.ext
  intro n
  have hh := congrArg (fun χ : Irr (normalN φ) => χ (normalEquiv φ n)) h
  simpa using hh

theorem normalEquiv_conjugation (a : Ambient φ) (n : N) :
    (normalEquiv φ).symm (MulAut.conjNormal a (normalEquiv φ n)) =
      a.left * φ a.right n * a.left⁻¹ := by
  change (a * SemidirectProduct.inl n * a⁻¹).left = _
  simp [SemidirectProduct.mul_left, SemidirectProduct.inv_left, mul_assoc]

theorem normalEquiv_conjugation_inr (e : O × P) (n : N) :
    (normalEquiv φ).symm
      ((MulAut.conjNormal (SemidirectProduct.inr e : Ambient φ)).symm (normalEquiv φ n)) =
      (φ e).symm n := by
  change (normalEquiv φ).symm
    (MulAut.conjNormal ((SemidirectProduct.inr e : Ambient φ)⁻¹) (normalEquiv φ n)) = _
  rw [normalEquiv_conjugation]
  simp

theorem bottomCharacter_invariant (ρ : Irr N)
    (hinv : ∀ e : O × P, ∀ n : N, ρ (φ e n) = ρ n)
    (a : Ambient φ) (x : normalN φ) :
    bottomCharacter φ ρ (MulAut.conjNormal a x) = bottomCharacter φ ρ x := by
  obtain ⟨n, rfl⟩ := (normalEquiv φ).surjective x
  rw [bottomCharacter_apply, normalEquiv_conjugation, Irr.apply_conj,
    hinv, bottomCharacter_apply, MulEquiv.symm_apply_apply]

theorem bottomCharacter_automorphism (ρ : Irr N) (e : O × P) :
    Irr.automorphism (MulAut.conjNormal (SemidirectProduct.inr e : Ambient φ))
      (bottomCharacter φ ρ) = bottomCharacter φ (Irr.automorphism (φ e) ρ) := by
  apply Irr.ext
  intro x
  obtain ⟨n, rfl⟩ := (normalEquiv φ).surjective x
  simp only [Irr.automorphism_apply, bottomCharacter_apply,
    normalEquiv_conjugation_inr, MulEquiv.symm_apply_apply]

def twoAction : P →* MulAut N := φ.comp (MonoidHom.inr O P)

def normalBasicSet (ℬ : Set (Irr N)) : Set (Irr (normalN φ)) := bottomCharacter φ '' ℬ

theorem bottomCharacter_mem_normalBasicSet (ℬ : Set (Irr N)) (ρ : Irr N) (hρ : ρ ∈ ℬ) :
    bottomCharacter φ ρ ∈ normalBasicSet φ ℬ := ⟨ρ, hρ, rfl⟩

theorem normalBasicSet_stable (ℬ : Set (Irr N)) (hℬ : IsStable (twoAction φ) ℬ) :
    IsStable ((MulAut.conjNormal : Ambient φ →* MulAut (normalN φ)).comp
      (twoComplement φ).subtype) (normalBasicSet φ ℬ) := by
  intro g χ hχ
  obtain ⟨p, hp⟩ := g.property
  obtain ⟨ρ, hρ, rfl⟩ := hχ
  refine ⟨Irr.automorphism (twoAction φ p) ρ, hℬ p ρ hρ, ?_⟩
  change bottomCharacter φ (Irr.automorphism (φ (1, p)) ρ) =
    Irr.automorphism (MulAut.conjNormal (g : Ambient φ)) (bottomCharacter φ ρ)
  rw [← hp]
  exact (bottomCharacter_automorphism φ ρ (1, p)).symm

def selectedNormalEquiv (ℬ : Set (Irr N)) : Selected ℬ ≃ Selected (normalBasicSet φ ℬ) :=
  Equiv.ofBijective
    (fun i => selectedElement (normalBasicSet φ ℬ) (bottomCharacter φ (selectedCharacter i))
      (bottomCharacter_mem_normalBasicSet φ ℬ _ (selectedCharacter_mem i)))
    ⟨by
      intro i j h
      apply selectedCharacter_injective ℬ
      apply bottomCharacter_injective φ
      exact congrArg selectedCharacter h,
    by
      intro j
      obtain ⟨ρ, hρ, hχ⟩ := selectedCharacter_mem j
      refine ⟨selectedElement ℬ ρ hρ, ?_⟩
      apply selectedCharacter_injective (normalBasicSet φ ℬ)
      exact hχ⟩

@[simp] theorem selectedNormalEquiv_character (ℬ : Set (Irr N)) (i : Selected ℬ) :
    selectedCharacter (selectedNormalEquiv φ ℬ i) = bottomCharacter φ (selectedCharacter i) := rfl

def middleCharacter (α : Irr (N ⋊[oddAction φ] O)) : Irr (middleL φ) :=
  Irr.ofOrdinary (α.realization.pullbackOfEquiv (middleEquiv φ).symm)

@[simp] theorem middleCharacter_apply (α : Irr (N ⋊[oddAction φ] O)) (x : middleL φ) :
    middleCharacter φ α x = α ((middleEquiv φ).symm x) :=
  congrFun α.realization_character ((middleEquiv φ).symm x)

@[simp] theorem middleCharacter_field (α : Irr (N ⋊[oddAction φ] O)) :
    (middleCharacter φ α).field = α.field :=
  (α.realization.pullback_field (middleEquiv φ).symm.toMonoidHom
    (middleEquiv φ).symm.surjective).trans α.realization_field

theorem middleCharacter_normalValues (ρ : Irr N) (α : Irr (N ⋊[oddAction φ] O))
    (hαρ : ∀ n : N, α (SemidirectProduct.inl n) = ρ n) (x : normalN φ) :
    middleCharacter φ α ⟨x.val, normalN_le_middleL φ x.property⟩ =
      bottomCharacter φ ρ x := by
  obtain ⟨n, rfl⟩ := (normalEquiv φ).surjective x
  rw [middleCharacter_apply, bottomCharacter_apply, MulEquiv.symm_apply_apply]
  exact hαρ n

end Feit.AbelianTwoSemidirectGeometry
