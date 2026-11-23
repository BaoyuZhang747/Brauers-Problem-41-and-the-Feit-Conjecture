import Feit.SelectiveExtensionDuality
import Feit.CyclicIrreducibleExtension
import Feit.CyclicExtensionTorsor

/-!
# A field-preserving extension for a selective coefficient involution

The source statement `exc:selective-odd-extension` is assembled on the actual
ordinary extension fiber. Extension existence, the twist torsor, and the
field conclusion are constructed. Only published Brauer realization is explicit.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

theorem selective_odd_extension [IsCyclic (A ⧸ N)]
    (hodd : Odd (Nat.card (A ⧸ N))) (h : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N, θ (conjugationAction N a n) = θ n)
    (τ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (hτ : Function.Involutive τ)
    (hroots : ∀ z : cyclotomicClosure, z ^ Nat.card (A ⧸ N) = 1 → τ z = z⁻¹)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ.closureValue (subgroupAut N j hj n) = τ (θ.closureValue n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a) :
    ∃ X : CharacterExtensions N θ, X.val.field = θ.field := by
  letI : Nonempty (CharacterExtensions N θ) :=
    CyclicIrreducibleExtension.nonempty_characterExtensions N θ hinv
  letI : Torsor (A ⧸ N →* ℂˣ) (CharacterExtensions N θ) := inferInstance
  let f := selectiveDuality N θ h τ hτ j hj hθ
  have hf : OddAffineTorsor.IsAffineInversion f :=
    selectiveDuality_smul N θ h τ hτ j hj hθ hquot hroots
  obtain ⟨X, hX, hu⟩ := OddAffineTorsor.exists_unique_fixed_of_square_bijective
    (cyclicLinearCharacters_square_bijective hodd) f hf
  refine ⟨X, field_eq_of_all_galois_fixed N θ h X ?_⟩
  intro σ hσ
  apply hu
  rw [show f (galois N θ h σ hσ X) = galois N θ h σ hσ (f X) from
    selectiveDuality_commute_galois N θ h τ hτ j hj hθ σ hσ X, hX]

end Feit.CharacterExtensions
