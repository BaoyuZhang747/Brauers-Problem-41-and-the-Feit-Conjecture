import Feit.RepresentationHomNaturalBaseChangeR18
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.RingTheory.TensorProduct.Basic

/-! The SAME natural Hom map is multiplicative on self-intertwiners.
Its established linear equivalence therefore gives the actual algebra equivalence. -/

noncomputable section
open scoped TensorProduct
open Representation
open Feit.RepresentationHomNaturalBaseChangeR18

namespace Feit.RepresentationEndNaturalBaseChangeR18

variable {k G V : Type*} [Field k] [Monoid G] [Finite G]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (K : Type*) [Field K] [Algebra k K] (ρ : Representation k G V)

theorem homBaseChange_one :
    homBaseChange K ρ ρ (1 : K ⊗[k] IntertwiningMap ρ ρ) = 1 := by
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro z
  change homBaseChange K ρ ρ 1 z = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a v =>
      rw [Algebra.TensorProduct.one_def, homBaseChange_tmul_apply]
      simp

theorem homBaseChange_mul (x y : K ⊗[k] IntertwiningMap ρ ρ) :
    homBaseChange K ρ ρ (x * y) =
      homBaseChange K ρ ρ x * homBaseChange K ρ ρ y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]
  | tmul a T =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => simp only [mul_add, map_add, hy, hz]
      | tmul b S =>
          apply IntertwiningMap.ext
          apply LinearMap.ext
          intro z
          change homBaseChange K ρ ρ ((a ⊗ₜ[k] T) * (b ⊗ₜ[k] S)) z =
            homBaseChange K ρ ρ (a ⊗ₜ[k] T) (homBaseChange K ρ ρ (b ⊗ₜ[k] S) z)
          induction z using TensorProduct.induction_on with
          | zero => simp
          | add z w hz hw => simp only [map_add, hz, hw]
          | tmul c v =>
              simp only [Algebra.TensorProduct.tmul_mul_tmul,
                homBaseChange_tmul_apply, IntertwiningMap.mul_apply, mul_assoc]

/-- Natural scalar extension of the full algebra of self-intertwiners. -/
def endBaseChangeEquiv :
    K ⊗[k] IntertwiningMap ρ ρ ≃ₐ[K]
      IntertwiningMap (IntegralReduction.baseChange (k := K) ρ)
        (IntegralReduction.baseChange (k := K) ρ) :=
  AlgEquiv.ofLinearEquiv (homBaseChangeEquiv K ρ ρ)
    (homBaseChange_one K ρ) (homBaseChange_mul K ρ)

theorem endBaseChangeEquiv_toLinearEquiv :
    (endBaseChangeEquiv K ρ).toLinearEquiv = homBaseChangeEquiv K ρ ρ := rfl

theorem endBaseChangeEquiv_tmul_apply
    (a b : K) (T : IntertwiningMap ρ ρ) (v : V) :
    endBaseChangeEquiv K ρ (a ⊗ₜ[k] T) (b ⊗ₜ[k] v) =
      (a * b) ⊗ₜ[k] T v :=
  homBaseChangeEquiv_tmul_apply K ρ ρ a b T v

end Feit.RepresentationEndNaturalBaseChangeR18
