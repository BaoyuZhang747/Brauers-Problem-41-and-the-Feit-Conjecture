import Feit.CharacterTwistRestrictionR3
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Actual determinant-character twists on GL. The determinant is the
literal matrix determinant and the restriction map is the literal toGL
inclusion of SL. The twist preserves irreducibility on GL and leaves all
restricted operators, values, fields and constituent multiplicities on SL
unchanged. This does not identify a change in a semisimple parameter. -/

noncomputable section
namespace Feit.LinearDeterminantTwistR3

variable (F : Type*) [Field F] (n : Type*) [Fintype n] [DecidableEq n]

section Representation
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (ℓ : Fˣ →* Kˣ) (ρ : Representation K (Matrix n n F)ˣ V)

theorem representation_restriction :
    (WreathTensor.scalarTwist (ℓ.comp Matrix.GeneralLinearGroup.det) ρ).comp
        Matrix.SpecialLinearGroup.toGL = ρ.comp Matrix.SpecialLinearGroup.toGL :=
  CharacterTwistRestrictionR3.representation_comp Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL (fun s => Matrix.SpecialLinearGroup.coeToGL_det s) ℓ ρ

theorem representation_irreducible_iff :
    Representation.IsIrreducible (WreathTensor.scalarTwist
      (ℓ.comp Matrix.GeneralLinearGroup.det) ρ) ↔ Representation.IsIrreducible ρ :=
  scalarTwist_irreducible_iff _ _

end Representation

variable (ℓ : Fˣ →* ℂˣ)

theorem ordinary_restriction (ρ : OrdinaryIrreducibleCharacter (Matrix n n F)ˣ) :
    (ρ.twist (ℓ.comp Matrix.GeneralLinearGroup.det)).character ∘
        Matrix.SpecialLinearGroup.toGL = ρ.character ∘ Matrix.SpecialLinearGroup.toGL :=
  CharacterTwistRestrictionR3.ordinary_character_comp Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL (fun s => Matrix.SpecialLinearGroup.coeToGL_det s) ℓ ρ

/-- The actual irreducible character obtained by tensoring with a determinant line. -/
def twist (χ : Irr (Matrix n n F)ˣ) : Irr (Matrix n n F)ˣ :=
  χ.twist (ℓ.comp Matrix.GeneralLinearGroup.det)

@[simp] theorem twist_apply (χ : Irr (Matrix n n F)ˣ) (g : (Matrix n n F)ˣ) :
    twist F n ℓ χ g = (ℓ (Matrix.GeneralLinearGroup.det g) : ℂ) * χ g :=
  Irr.twist_apply _ _ _

theorem twist_degree (χ : Irr (Matrix n n F)ˣ) :
    (twist F n ℓ χ).degree = χ.degree := Irr.twist_degree _ _

theorem twist_restriction (χ : Irr (Matrix n n F)ˣ) :
    ((twist F n ℓ χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) =
      ((χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) :=
  CharacterTwistRestrictionR3.irr_character_comp Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL (fun s => Matrix.SpecialLinearGroup.coeToGL_det s) ℓ χ

theorem twist_restricted_field (χ : Irr (Matrix n n F)ˣ) :
    characterField ((twist F n ℓ χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) =
      characterField ((χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) :=
  congrArg characterField (twist_restriction F n ℓ χ)

variable [Finite F]

theorem twist_pairing (θ : Matrix.SpecialLinearGroup n F → ℂ) (χ : Irr (Matrix n n F)ˣ) :
    characterInnerProduct θ
      ((twist F n ℓ χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) =
    characterInnerProduct θ ((χ : (Matrix n n F)ˣ → ℂ) ∘ Matrix.SpecialLinearGroup.toGL) :=
  congrArg (characterInnerProduct θ) (twist_restriction F n ℓ χ)

theorem twist_liesAbove_iff (θ : Irr (Matrix.SpecialLinearGroup n F))
    (χ : Irr (Matrix n n F)ˣ) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ (twist F n ℓ χ) ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL θ χ :=
  CharacterTwistRestrictionR3.irr_liesAbove_iff Matrix.GeneralLinearGroup.det
    Matrix.SpecialLinearGroup.toGL (fun s => Matrix.SpecialLinearGroup.coeToGL_det s) ℓ θ χ

end Feit.LinearDeterminantTwistR3
