import Feit.DeterminantRestrictionCountsR4
import Feit.GeneralLinearDeterminantQuotientR3

/-!
# Actual GL-to-SL restriction and determinant selftwists

The restriction uses the literal matrix inclusion of SL.  The twisting lines
are genuine characters of the field's unit group composed with the original
matrix determinant.  Multiplicity-freeness, the count and the inertia
annihilator are proved group-theoretic consequences, not parameter-label
statements from a character table.
-/

noncomputable section
namespace Feit.LinearDeterminantRestrictionR4

variable (K : Type) [Field K] [Finite K]
  (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

local notation "GL" => (Matrix n n K)ˣ
local notation "SL" => Matrix.SpecialLinearGroup n K
local notation "δ" => (Matrix.GeneralLinearGroup.det : GL →* Kˣ)
local notation "j" => (Matrix.SpecialLinearGroup.toGL : SL →* GL)

theorem constituents_card (χ : Irr GL) :
    Nat.card {θ : Irr SL // Irr.LiesAbove j θ χ} =
      Nat.card {ℓ : Kˣ →* ℂˣ // χ.twist (ℓ.comp δ) = χ} :=
  DeterminantRestrictionCountsR4.constituents_card_eq_selftwists_card δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n)
    Matrix.GeneralLinearGroup.det_surjective χ

theorem pairing_zero_or_one (χ : Irr GL) (θ : Irr SL) :
    characterInnerProduct (θ : SL → ℂ) ((χ : GL → ℂ) ∘ j) = 0 ∨
    characterInnerProduct (θ : SL → ℂ) ((χ : GL → ℂ) ∘ j) = 1 :=
  DeterminantRestrictionCountsR4.pairing_zero_or_one δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n)
    Matrix.GeneralLinearGroup.det_surjective χ θ

theorem pairing_eq_one (χ : Irr GL) (θ : Irr SL) (hθ : Irr.LiesAbove j θ χ) :
    characterInnerProduct (θ : SL → ℂ) ((χ : GL → ℂ) ∘ j) = 1 :=
  DeterminantRestrictionCountsR4.pairing_eq_one δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n)
    Matrix.GeneralLinearGroup.det_surjective χ θ hθ

/-- Representation inertia of the original SL constituent in its literal
determinant-kernel coordinates. -/
abbrev inertia (θ : Irr SL) : Subgroup GL :=
  DeterminantRestrictionCountsR4.inertia δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n) θ

omit [Nonempty n] in
theorem constituents_card_eq_inertia_index (χ : Irr GL) (θ : Irr SL)
    (hθ : Irr.LiesAbove j θ χ) :
    Nat.card {ψ : Irr SL // Irr.LiesAbove j ψ χ} = (inertia K n θ).index :=
  DeterminantRestrictionCountsR4.constituents_card_eq_inertia_index δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n) χ θ hθ

theorem mem_inertia_iff (χ : Irr GL) (θ : Irr SL)
    (hθ : Irr.LiesAbove j θ χ) (g : GL) :
    g ∈ inertia K n θ ↔
      ∀ ℓ : Kˣ →* ℂˣ, χ.twist (ℓ.comp δ) = χ → ℓ (δ g) = 1 :=
  DeterminantRestrictionCountsR4.mem_inertia_iff δ j
    Matrix.SpecialLinearGroup.toGL_injective
    (GeneralLinearDeterminantQuotientR3.determinant_ker K n)
    Matrix.GeneralLinearGroup.det_surjective χ θ hθ g

end Feit.LinearDeterminantRestrictionR4
