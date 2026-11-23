import Feit.ExtensionDuality
import Feit.OddLinearCharacters

/-!
# Assembly of odd duality from the actual extension torsor

The action below is the existing literal quotient-character twist. Its free
transitivity and nonemptiness are explicit outstanding representation-theoretic
inputs in this intermediate theorem; they are not published assumptions and
must be discharged by the cyclic-extension construction before source acceptance.
-/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal] (θ : Irr N)

theorem odd_duality_of_extension_torsor [IsCyclic (A ⧸ N)]
    (hodd : Odd (Nat.card (A ⧸ N))) (h : BrauerRealisationInput A)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hθ : ∀ n : N, θ (subgroupAut N j hj n) = star (θ n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a)
    (hne : Nonempty (CharacterExtensions N θ))
    (hfree : ∀ X Y : CharacterExtensions N θ, ∃! ℓ : A ⧸ N →* ℂˣ, ℓ • X = Y) :
    ∃ X : CharacterExtensions N θ,
      (∀ a : A, X (j a) = star (X a)) ∧ X.val.field = θ.field ∧
      ∀ Y : CharacterExtensions N θ, (∀ a : A, Y (j a) = star (Y a)) → Y = X := by
  letI : Nonempty (CharacterExtensions N θ) := hne
  letI : Torsor (A ⧸ N →* ℂˣ) (CharacterExtensions N θ) :=
    { toMulAction := inferInstance
      sdiv := fun X Y => Classical.choose (hfree Y X)
      sdiv_smul' := fun X Y => (Classical.choose_spec (hfree Y X)).1
      smul_sdiv' := fun ℓ X => ((Classical.choose_spec (hfree X (ℓ • X))).2 ℓ rfl).symm }
  let f := duality N θ h j hj hθ
  have hf : OddAffineTorsor.IsAffineInversion f := duality_smul N θ h j hj hθ hquot
  obtain ⟨X, hX, huniq⟩ := OddAffineTorsor.exists_unique_fixed_of_square_bijective
    (cyclicLinearCharacters_square_bijective hodd) f hf
  have hfield : X.val.field = θ.field := by
    apply field_eq_of_all_galois_fixed N θ h X
    intro σ hσ
    apply huniq
    change f (galois N θ h σ hσ X) = galois N θ h σ hσ X
    rw [show f (galois N θ h σ hσ X) = galois N θ h σ hσ (f X) from
      duality_commute_galois N θ h j hj hθ σ hσ X, hX]
  refine ⟨X, (duality_fixed_iff N θ h j hj hθ X).mp hX, hfield, ?_⟩
  intro Y hY
  exact huniq Y ((duality_fixed_iff N θ h j hj hθ Y).mpr hY)

end Feit.CharacterExtensions
