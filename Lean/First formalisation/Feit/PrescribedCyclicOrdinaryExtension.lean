import Feit.CharacterExtensionRestrictionSurjective

/-! Constructing an ordinary extension with prescribed middle restriction.
An invariant normal character first extends across the actual cyclic quotient;
surjective restriction of quotient lines then corrects its middle restriction.
The output is an inhabited literal CharacterExtensions B alpha, with no
extension-existence or finite-cyclotomic-realisation premise. -/

noncomputable section
namespace Feit.CharacterExtensions

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
  (ρ : Irr N) (B : Subgroup A) [B.Normal] (hNB : N ≤ B)
  (α : Irr B)

omit [B.Normal] in
/-- Source-shaped character restriction supplies the actual intermediate
extension in the pre-existing surjectivity theorem. -/
theorem nonempty_of_invariant_prescribed_restriction
    (hinv : ∀ a : A, ∀ n : N, ρ (conjugationAction N a n) = ρ n)
    (hαρ : ∀ n : N, α ⟨n.val, hNB n.property⟩ = ρ n) :
    Nonempty (CharacterExtensions B α) := by
  let Y : CharacterExtensions (N.subgroupOf B) (normalCharacter N ρ B hNB) :=
    ⟨α, fun n => by
      rw [normalCharacter_apply]
      exact hαρ (Subgroup.subgroupOfEquivOfLe hNB n)⟩
  obtain ⟨X, hX⟩ := restriction_surjective_of_invariant N ρ B hNB hinv Y
  refine ⟨⟨X.val, fun b => ?_⟩⟩
  have hb := congrArg (fun Z : CharacterExtensions (N.subgroupOf B)
    (normalCharacter N ρ B hNB) => Z b) hX
  simpa only [restriction_apply] using hb

omit [Finite A] [IsCyclic (A ⧸ N)] in
/-- Every actual extension forces its prescribed normal restriction to be
invariant under the whole ambient group. -/
theorem invariant_of_extension (X : CharacterExtensions B α) (a : A) (b : B) :
    α (conjugationAction B a b) = α b := by
  rw [← X.property (conjugationAction B a b), ← X.property b]
  exact X.val.apply_conj b a

omit [Finite A] [B.Normal] [IsCyclic (A ⧸ N)] in
/-- When the prescribed subgroup is the whole group, the same extension has
exactly the original character field. -/
theorem field_eq_of_subgroup_eq_top (X : CharacterExtensions B α) (hB : B = ⊤) :
    X.val.field = α.field := by
  have hsurj : Function.Surjective B.subtype := by
    intro a
    refine ⟨⟨a, ?_⟩, rfl⟩
    rw [hB]
    trivial
  have heq : (X.val : A → ℂ) ∘ B.subtype = (α : B → ℂ) :=
    funext X.property
  exact (characterField_comp_eq_of_surjective (X.val : A → ℂ) B.subtype hsurj).symm.trans
    (congrArg characterField heq)

end Feit.CharacterExtensions
