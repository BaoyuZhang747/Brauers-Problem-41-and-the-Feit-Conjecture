import Feit.PrescribedCyclicOrdinaryExtension
import Feit.SourceCyclicDetectorGroups
import Feit.OrdinaryInertiaUnramified

/-! The opening paragraph of cla:integral-extension-detector, on the literal
source subgroup L = N sup zpowers(phi^F). Cyclicity is derived from the actual
semidirect complement. An invariant rho and prescribed extension alpha give
an actual global extension X. The F=1 branch has L=top and exactly the same
character field for every such X, so its unramifiedness follows directly.
No initial X, finite realisation, or extension-existence premise is supplied. -/

noncomputable section
namespace Feit.SourceCyclicDetectorGroups

open CyclicSemidirectDetectorGeometry NumberField

variable {A : Type*} [Group A] [Finite A]
  (N : Subgroup A) [N.Normal] (φ : A)
  (hsplit : N.IsComplement' (Subgroup.zpowers φ))

include hsplit

/-- The actual source geometry makes every prescribed middle extension
extendible to A; no order factorization or F>1 hypothesis is needed. -/
theorem nonempty_prescribed_extension (F : ℕ) (ρ : Irr N)
    (α : Irr (overgroup N φ F))
    (hinv : ∀ a : A, ∀ n : N, ρ (conjugationAction N a n) = ρ n)
    (hαρ : ∀ n : N,
      α ⟨n.val, (show N ≤ overgroup N φ F from le_sup_left) n.property⟩ = ρ n) :
    Nonempty (CharacterExtensions (overgroup N φ F) α) := by
  let : IsCyclic (A ⧸ N) := quotient_cyclic N φ hsplit
  exact CharacterExtensions.nonempty_of_invariant_prescribed_restriction
    N ρ (overgroup N φ F) le_sup_left α hinv hαρ

/-- The invariance of the chosen middle extension follows from actual
extension existence, rather than being an added source hypothesis. -/
theorem prescribed_middle_invariant (F : ℕ) (ρ : Irr N)
    (α : Irr (overgroup N φ F))
    (hinv : ∀ a : A, ∀ n : N, ρ (conjugationAction N a n) = ρ n)
    (hαρ : ∀ n : N,
      α ⟨n.val, (show N ≤ overgroup N φ F from le_sup_left) n.property⟩ = ρ n) :
    letI := overgroup_normal N φ hsplit F
    ∀ (a : A) (b : overgroup N φ F), α (conjugationAction (overgroup N φ F) a b) = α b := by
  let := overgroup_normal N φ hsplit F
  let X := Classical.choice (nonempty_prescribed_extension N φ hsplit F ρ α hinv hαρ)
  exact CharacterExtensions.invariant_of_extension (overgroup N φ F) α X

omit [Finite A] [N.Normal] in
theorem overgroup_eq_top_of_factor_one (F : ℕ) (hF : F = 1) :
    overgroup N φ F = ⊤ := by
  simpa only [overgroup, hF, pow_one] using hsplit.sup_eq_top

omit [Finite A] [N.Normal] in
/-- This field equality concerns each original X in the source fibre. -/
theorem prescribed_field_eq_of_factor_one (F : ℕ) (hF : F = 1)
    (α : Irr (overgroup N φ F)) (X : CharacterExtensions (overgroup N φ F) α) :
    X.val.field = α.field :=
  CharacterExtensions.field_eq_of_subgroup_eq_top (overgroup N φ F) α X
    (overgroup_eq_top_of_factor_one N φ hsplit F hF)

omit [Finite A] [N.Normal] in
/-- The source's F=1 case requires only the stated unramifiedness of alpha's
field, because the same X has exactly that field. -/
theorem prescribed_unramified_of_factor_one (F : ℕ) (hF : F = 1)
    (α : Irr (overgroup N φ F)) (X : CharacterExtensions (overgroup N φ F) α)
    (ℓ : ℕ)
    (he : (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 α.field) = 1) :
    (Ideal.span {(ℓ : ℤ)}).ramificationIdxIn (𝓞 X.val.field) = 1 := by
  rw [prescribed_field_eq_of_factor_one N φ hsplit F hF α X]
  exact he

end Feit.SourceCyclicDetectorGroups
