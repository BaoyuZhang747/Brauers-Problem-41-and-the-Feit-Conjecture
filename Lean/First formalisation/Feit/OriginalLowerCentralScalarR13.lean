import Feit.OriginalParabolicCoefficientCovarianceR13

/-! The single original lower projective system is scalar at every element
of the full original centralizer. The scalar is derived by Schur's lemma. -/
noncomputable section
namespace Feit.OriginalLowerCentralScalarR13
open InvariantCharacterIntertwiners CyclicIrreducibleExtension

variable {A V : Type} [Group A] [Fintype A]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (N H : Subgroup A) [N.Normal]
  (τ : Representation ℂ (N.subgroupOf H) V) [Representation.IsIrreducible τ]
  (hinv : ∀ h : H, ∀ l : N.subgroupOf H,
    τ.character (conjugationAction (N.subgroupOf H) h l) = τ.character l)

theorem centralizer_conjugation (c : Subgroup.centralizer (N : Set A)) (n : N) :
    conjugationAction N (c : A) n = n := by
  apply Subtype.ext
  change (c : A) * (n : A) * (c : A)⁻¹ = (n : A)
  rw [← c.property (n : A) n.property, mul_assoc, mul_inv_cancel, mul_one]

theorem exists_lower_scalar
    (hC : Subgroup.centralizer (N : Set A) ≤ H)
    (c : Subgroup.centralizer (N : Set A)) :
    ∃ z : ℂˣ, projective (N.subgroupOf H) τ hinv ⟨(c : A), hC c.property⟩ =
      scalarUnit z := by
  apply scalar_unit_of_commutes τ
  intro l
  have hl : conjugationAction (N.subgroupOf H)
      (⟨(c : A), hC c.property⟩ : H) l = l := by
    apply Subtype.ext
    apply Subtype.ext
    change (c : A) * ((l : H) : A) * (c : A)⁻¹ = ((l : H) : A)
    rw [← c.property ((l : H) : A) l.property, mul_assoc, mul_inv_cancel, mul_one]
  change projective (N.subgroupOf H) τ hinv ⟨(c : A), hC c.property⟩ * τ.asGroupHom l =
    τ.asGroupHom l * projective (N.subgroupOf H) τ hinv ⟨(c : A), hC c.property⟩
  rw [projective_intertwines, hl]

end Feit.OriginalLowerCentralScalarR13
