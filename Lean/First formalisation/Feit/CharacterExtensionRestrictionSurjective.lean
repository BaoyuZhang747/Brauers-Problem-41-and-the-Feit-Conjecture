import Feit.CharacterExtensionRestriction
import Feit.CyclicCharacterRestriction

/-!
# Prescribing an intermediate cyclic extension

Any existing global extension can be adjusted by an actual quotient line to
match a prescribed intermediate extension. Cyclic extension existence then
removes the need to supply an initial global extension.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
  [IsCyclic (A ⧸ N)] (θ : Irr N) (B : Subgroup A) (hNB : N ≤ B)

/-- The required correction is a genuine line of the original quotient. -/
theorem exists_twist_restriction_eq (X : CharacterExtensions N θ)
    (Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N θ B hNB)) :
    ∃ ℓ : A ⧸ N →* ℂˣ, restriction N θ B hNB (ℓ • X) = Y := by
  obtain ⟨t, ht, _⟩ := existsUnique_twist (N.subgroupOf B)
    (normalCharacter N θ B hNB) (restriction N θ B hNB X) Y
  let χ := t.comp (QuotientGroup.mk' (N.subgroupOf B))
  have hχ : N.subgroupOf B ≤ χ.ker := by
    intro n hn
    change t (QuotientGroup.mk' (N.subgroupOf B) n) = 1
    have hqn : QuotientGroup.mk' (N.subgroupOf B) n = 1 :=
      (QuotientGroup.eq_one_iff n).mpr hn
    rw [hqn, map_one]
  obtain ⟨ψ, hψ, hψB⟩ :=
    CyclicCharacterRestriction.exists_extension_killing_normal N B χ hχ
  let ℓ : A ⧸ N →* ℂˣ := QuotientGroup.lift N ψ hψ
  have hℓ : ℓ.comp (quotientInclusion N B) = t := by
    apply MonoidHom.ext
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (N.subgroupOf B) q
    change ψ (b : A) = t (QuotientGroup.mk' (N.subgroupOf B) b)
    exact DFunLike.congr_fun hψB b
  refine ⟨ℓ, ?_⟩
  rw [restriction_smul, hℓ, ht]

/-- Once the global fiber is nonempty, genuine restriction is surjective. -/
theorem restriction_surjective [Nonempty (CharacterExtensions N θ)] :
    Function.Surjective (restriction N θ B hNB) := by
  intro Y
  let X : CharacterExtensions N θ := Classical.choice inferInstance
  obtain ⟨ℓ, hℓ⟩ := exists_twist_restriction_eq N θ B hNB X Y
  exact ⟨ℓ • X, hℓ⟩

/-- Actual cyclic invariance supplies the initial extension, so every prescribed
intermediate extension is obtained without an extension-existence premise. -/
theorem restriction_surjective_of_invariant
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n) :
    Function.Surjective (restriction N θ B hNB) := by
  letI := CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv
  exact restriction_surjective N θ B hNB

end Feit.CharacterExtensions
