import Feit.CharacterTwistRestrictionR3
import Feit.StandardUnitaryDeterminantQuotientR3

/-! Determinant-character twists on the genuine finite identity-Gram GU.
The scalar character is defined on the actual norm-one subgroup, and the
determinant is the literal matrix determinant with its proved codomain.
Restriction along the original SU inclusion leaves the same operators,
values, fields and constituents. No semisimple parameter translation or
formula-labelled character comparison is supplied by this module. -/

noncomputable section
namespace Feit.UnitaryDeterminantTwistR3
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2) (n : ℕ)

section Representation
variable {C V : Type*} [Field C] [AddCommGroup V] [Module C V]
    (ℓ : normOneUnits F K hquad →* Cˣ) (ρ : Representation C (standardGU F K hquad n) V)

theorem representation_restriction :
    (WreathTensor.scalarTwist (ℓ.comp (determinantHom F K hquad n)) ρ).comp
      (toGU F K hquad n) = ρ.comp (toGU F K hquad n) :=
  CharacterTwistRestrictionR3.representation_comp (determinantHom F K hquad n)
    (toGU F K hquad n) (determinantHom_toGU F K hquad n) ℓ ρ

theorem representation_irreducible_iff :
    Representation.IsIrreducible (WreathTensor.scalarTwist
      (ℓ.comp (determinantHom F K hquad n)) ρ) ↔ Representation.IsIrreducible ρ :=
  scalarTwist_irreducible_iff _ _

end Representation

variable (ℓ : normOneUnits F K hquad →* ℂˣ)

theorem ordinary_restriction (ρ : OrdinaryIrreducibleCharacter (standardGU F K hquad n)) :
    (ρ.twist (ℓ.comp (determinantHom F K hquad n))).character ∘ (toGU F K hquad n) =
      ρ.character ∘ (toGU F K hquad n) :=
  CharacterTwistRestrictionR3.ordinary_character_comp (determinantHom F K hquad n)
    (toGU F K hquad n) (determinantHom_toGU F K hquad n) ℓ ρ

/-- Tensor the actual GU irreducible with the determinant line. -/
def twist (χ : Irr (standardGU F K hquad n)) : Irr (standardGU F K hquad n) :=
  χ.twist (ℓ.comp (determinantHom F K hquad n))

@[simp] theorem twist_apply (χ : Irr (standardGU F K hquad n)) (g : standardGU F K hquad n) :
    twist F K hquad n ℓ χ g = (ℓ (determinantHom F K hquad n g) : ℂ) * χ g :=
  Irr.twist_apply _ _ _

theorem twist_degree (χ : Irr (standardGU F K hquad n)) :
    (twist F K hquad n ℓ χ).degree = χ.degree := Irr.twist_degree _ _

theorem twist_restriction (χ : Irr (standardGU F K hquad n)) :
    ((twist F K hquad n ℓ χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) =
      ((χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) :=
  CharacterTwistRestrictionR3.irr_character_comp (determinantHom F K hquad n)
    (toGU F K hquad n) (determinantHom_toGU F K hquad n) ℓ χ

theorem twist_restricted_field (χ : Irr (standardGU F K hquad n)) :
    characterField ((twist F K hquad n ℓ χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) =
      characterField ((χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) :=
  congrArg characterField (twist_restriction F K hquad n ℓ χ)

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem twist_pairing (θ : standardSU F K hquad n → ℂ) (χ : Irr (standardGU F K hquad n)) :
    characterInnerProduct θ
      ((twist F K hquad n ℓ χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) =
    characterInnerProduct θ ((χ : standardGU F K hquad n → ℂ) ∘ (toGU F K hquad n)) :=
  congrArg (characterInnerProduct θ) (twist_restriction F K hquad n ℓ χ)

theorem twist_liesAbove_iff (θ : Irr (standardSU F K hquad n)) (χ : Irr (standardGU F K hquad n)) :
    Irr.LiesAbove (toGU F K hquad n) θ (twist F K hquad n ℓ χ) ↔
      Irr.LiesAbove (toGU F K hquad n) θ χ :=
  CharacterTwistRestrictionR3.irr_liesAbove_iff (determinantHom F K hquad n)
    (toGU F K hquad n) (determinantHom_toGU F K hquad n) ℓ θ χ

end Feit.UnitaryDeterminantTwistR3
