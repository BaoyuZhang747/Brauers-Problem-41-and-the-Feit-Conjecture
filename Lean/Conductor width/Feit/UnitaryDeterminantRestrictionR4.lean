import Feit.DeterminantRestrictionCountsR4
import Feit.StandardUnitaryDeterminantQuotientR3

/-!
# Actual GU-to-SU restriction and norm-one determinant selftwists

The ambient group is the literal identity-Gram unitary matrix group over a
genuine finite quadratic extension.  The restriction is along its original
determinant-one inclusion; twisting lines live on the actual norm-one units.
All group identifications and multiplicity statements are proved.  No
character-parameter action or individual constituent-field formula is assumed.
-/

noncomputable section
namespace Feit.UnitaryDeterminantRestrictionR4
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (n : ℕ)

local instance : Finite (standardGU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

local instance : IsCyclic (normOneUnits F K hquad) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

theorem toGU_injective : Function.Injective (toGU F K hquad n) := by
  intro u v h
  apply Subtype.ext
  exact congrArg (fun x : standardGU F K hquad n => x.val) h

theorem constituents_card (hn : 0 < n) (χ : Irr (standardGU F K hquad n)) :
    Nat.card {θ : Irr (standardSU F K hquad n) //
      Irr.LiesAbove (toGU F K hquad n) θ χ} =
    Nat.card {ℓ : normOneUnits F K hquad →* ℂˣ //
      χ.twist (ℓ.comp (determinantHom F K hquad n)) = χ} :=
  DeterminantRestrictionCountsR4.constituents_card_eq_selftwists_card
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n)
    (determinantHom_surjective F K hquad n hn) χ

theorem pairing_zero_or_one (hn : 0 < n) (χ : Irr (standardGU F K hquad n))
    (θ : Irr (standardSU F K hquad n)) :
    characterInnerProduct (θ : standardSU F K hquad n → ℂ)
      ((χ : standardGU F K hquad n → ℂ) ∘ toGU F K hquad n) = 0 ∨
    characterInnerProduct (θ : standardSU F K hquad n → ℂ)
      ((χ : standardGU F K hquad n → ℂ) ∘ toGU F K hquad n) = 1 :=
  DeterminantRestrictionCountsR4.pairing_zero_or_one
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n)
    (determinantHom_surjective F K hquad n hn) χ θ

theorem pairing_eq_one (hn : 0 < n) (χ : Irr (standardGU F K hquad n))
    (θ : Irr (standardSU F K hquad n)) (hθ : Irr.LiesAbove (toGU F K hquad n) θ χ) :
    characterInnerProduct (θ : standardSU F K hquad n → ℂ)
      ((χ : standardGU F K hquad n → ℂ) ∘ toGU F K hquad n) = 1 :=
  DeterminantRestrictionCountsR4.pairing_eq_one
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n)
    (determinantHom_surjective F K hquad n hn) χ θ hθ

/-- Actual representation inertia of the original SU constituent, using
only its literal identification with the determinant kernel. -/
abbrev inertia (θ : Irr (standardSU F K hquad n)) : Subgroup (standardGU F K hquad n) :=
  DeterminantRestrictionCountsR4.inertia
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n) θ

theorem constituents_card_eq_inertia_index (χ : Irr (standardGU F K hquad n))
    (θ : Irr (standardSU F K hquad n)) (hθ : Irr.LiesAbove (toGU F K hquad n) θ χ) :
    Nat.card {ψ : Irr (standardSU F K hquad n) //
      Irr.LiesAbove (toGU F K hquad n) ψ χ} = (inertia F K hquad n θ).index :=
  DeterminantRestrictionCountsR4.constituents_card_eq_inertia_index
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n) χ θ hθ

theorem mem_inertia_iff (hn : 0 < n) (χ : Irr (standardGU F K hquad n))
    (θ : Irr (standardSU F K hquad n)) (hθ : Irr.LiesAbove (toGU F K hquad n) θ χ)
    (g : standardGU F K hquad n) :
    g ∈ inertia F K hquad n θ ↔
      ∀ ℓ : normOneUnits F K hquad →* ℂˣ,
        χ.twist (ℓ.comp (determinantHom F K hquad n)) = χ →
          ℓ (determinantHom F K hquad n g) = 1 :=
  DeterminantRestrictionCountsR4.mem_inertia_iff
    (determinantHom F K hquad n) (toGU F K hquad n)
    (toGU_injective F K hquad n) (determinantHom_ker F K hquad n)
    (determinantHom_surjective F K hquad n hn) χ θ hθ g

end Feit.UnitaryDeterminantRestrictionR4
