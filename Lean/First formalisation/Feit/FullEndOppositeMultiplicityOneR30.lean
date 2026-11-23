import Feit.RationalMultiplicityOneExtensionR30
import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.LinearMap.Basic

/-! The full endomorphism algebra, with the GM precomposition orientation.
For the manuscript application R is the actual group algebra, Y is the
induced module and Z is the prescribed occurring irreducible module.
The simple-Hom and dimension dictionary are the general GM 3.1.18 input;
commutativity is derived from the full GM 3.2.5 algebra equivalence. -/
noncomputable section
namespace Feit.FullEndOppositeMultiplicityOneR30

variable (R Y Z : Type*) [Ring R] [Algebra ℂ R]
  [AddCommGroup Y] [Module ℂ Y] [Module R Y] [IsScalarTower ℂ R Y]
  [AddCommGroup Z] [Module ℂ Z] [Module R Z] [IsScalarTower ℂ R Z]

def precompositionModule : Module (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z) :=
  inferInstanceAs (Module (DomMulAct (Module.End R Y)) (Y →ₗ[R] Z))

local instance precompositionInstance : Module (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z) :=
  precompositionModule R Y Z

theorem precomposition_apply (e : (Module.End R Y)ᵐᵒᵖ)
    (f : Y →ₗ[R] Z) (y : Y) : (e • f) y = f (e.unop y) := rfl

local instance precompositionScalarTower : IsScalarTower ℂ (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z) where
  smul_assoc c e f := by
    apply LinearMap.ext
    intro y
    change f ((c • e.unop) y) = c • f (e.unop y)
    exact f.map_smul_of_tower c (e.unop y)

theorem hom_finrank_one
    (W : Type*) [CommGroup W]
    (fullAlgebra : (Module.End R Y)ᵐᵒᵖ ≃ₐ[ℂ] MonoidAlgebra ℂ W)
    [FiniteDimensional ℂ (Y →ₗ[R] Z)]
    (hsimple : IsSimpleModule (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z)) :
    Module.finrank ℂ (Y →ₗ[R] Z) = 1 := by
  letI : IsSimpleModule (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z) := hsimple
  letI : IsMulCommutative (Module.End R Y)ᵐᵒᵖ :=
    IsMulCommutative.of_comm fun a b => fullAlgebra.injective (by
      simp only [map_mul, mul_comm])
  exact IsSimpleModule.finrank_eq_one_of_isMulCommutative
    (k := ℂ) (A := (Module.End R Y)ᵐᵒᵖ) (V := Y →ₗ[R] Z)

theorem multiplicity_one
    (W : Type*) [CommGroup W]
    (fullAlgebra : (Module.End R Y)ᵐᵒᵖ ≃ₐ[ℂ] MonoidAlgebra ℂ W)
    [FiniteDimensional ℂ (Y →ₗ[R] Z)]
    (hsimple : IsSimpleModule (Module.End R Y)ᵐᵒᵖ (Y →ₗ[R] Z))
    (multiplicity : ℕ)
    (dimension_dictionary : Module.finrank ℂ (Y →ₗ[R] Z) = multiplicity) :
    multiplicity = 1 := by
  rw [← dimension_dictionary]
  exact hom_finrank_one R Y Z W fullAlgebra hsimple

end Feit.FullEndOppositeMultiplicityOneR30
