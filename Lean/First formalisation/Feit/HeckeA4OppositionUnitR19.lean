import Feit.HeckeA4PairActionR19
import Feit.TypeA4LongestWordUnitR13

/-! The quotient opposition is conjugation by the existing concrete
longest-word unit on every element. No new correction unit, component,
basis or splitting is chosen. -/
noncomputable section
open scoped TensorProduct
namespace Feit.HeckeA4OppositionUnitR19
open CoxeterHeckePresentationR2 TypeA4LongestWordR13
  TypeA4LongestWordUnitR13 HeckeA4PairActionR19

theorem delta_mul_opposition (q : ℚ) (x : TypeA ℚ 5 q) :
    delta q * x = opposition q x * delta q := by
  let f := (opposition q).toAlgHom
  change delta q * x = f x * delta q
  refine generator_induction ℚ (CoxeterMatrix.A 4) (fun _ => q)
    (P := fun y => delta q * y = f y * delta q) ?_ ?_ ?_ ?_ x
  · intro r
    rw [f.commutes]
    exact (_root_.Algebra.commutes r (delta q)).symm
  · intro i
    change delta q * simple q i = opposition q (simple q i) * delta q
    rw [show opposition q (simple q i) = simple q i.rev from
      opposition_generator q i]
    exact delta_mul_simple q i
  · intro a b ha hb
    rw [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb
    rw [map_mul]
    calc
      delta q * (a * b) = (delta q * a) * b := (mul_assoc _ _ _).symm
      _ = (f a * delta q) * b := by rw [ha]
      _ = f a * (delta q * b) := mul_assoc _ _ _
      _ = f a * (f b * delta q) := by rw [hb]
      _ = (f a * f b) * delta q := (mul_assoc _ _ _).symm

theorem opposition_eq_deltaUnit_conjugate (q : ℚ) (hq : q ≠ 0)
    (x : TypeA ℚ 5 q) :
    opposition q x = (deltaUnit q hq).val * x * ((deltaUnit q hq)⁻¹).val := by
  symm
  rw [deltaUnit_val, delta_mul_opposition, mul_assoc, ← deltaUnit_val q hq,
    Units.mul_inv, mul_one]

theorem swapOpposition_tmul_deltaUnit (q : ℚ) (hq : q ≠ 0)
    (x y : TypeA ℚ 5 q) :
    swapOpposition q (x ⊗ₜ[ℚ] y) =
      y ⊗ₜ[ℚ] ((deltaUnit q hq).val * x * ((deltaUnit q hq)⁻¹).val) := by
  rw [swapOpposition_tmul, opposition_eq_deltaUnit_conjugate q hq]

end Feit.HeckeA4OppositionUnitR19
