import Feit.RationalWeightedRegularR2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Flat.Basic

/-! A scalar square on a nonzero vector is positive when the actual
weighted regular matrix is self-adjoint and the algebra element is a unit.
The rational statement uses the literal real scalar extension. -/
noncomputable section
open scoped Matrix TensorProduct ComplexOrder
namespace Feit.PositiveRegularSquareR13
open WeightedRegularSemisimplicityR2

theorem scalar_pos {A W : Type*} [Ring A] [Algebra ℝ A]
    [Fintype W] [DecidableEq W] (b : Module.Basis W ℝ A)
    (weight : W → ℝ) (hpos : ∀ w, 0 < weight w)
    (d : A) (hd : IsUnit d)
    (hself : star (regularMatrix b weight hpos d) = regularMatrix b weight hpos d)
    (v : A) (hv : v ≠ 0) (c : ℝ) (hsquare : d * d * v = c • v) :
    0 < c := by
  let b' := rescaledBasis b weight hpos
  let M := regularMatrix b weight hpos d
  let x : W → ℝ := b'.repr v
  have hx : x ≠ 0 := by
    intro h
    apply hv
    apply b'.repr.injective
    ext w
    simpa only [x, Pi.zero_apply, map_zero, Finsupp.zero_apply] using congrFun h w
  have hM : IsUnit M := hd.map (regularMatrix b weight hpos)
  have hpositive : (M * M).PosDef := by
    have h := Matrix.PosDef.conjTranspose_mul_self M
      (Matrix.mulVec_injective_of_isUnit hM)
    change (star M * M).PosDef at h
    rw [hself] at h
    exact h
  have heigen : (M * M) *ᵥ x = c • x := by
    change (regularMatrix b weight hpos d * regularMatrix b weight hpos d) *ᵥ
      b'.repr v = _
    rw [← map_mul]
    change Algebra.leftMulMatrix b' (d * d) *ᵥ b'.repr v = _
    rw [Algebra.leftMulMatrix_mulVec_repr, hsquare, map_smul]
    rfl
  have hstrict := hpositive.dotProduct_mulVec_pos hx
  rw [heigen, dotProduct_smul, smul_eq_mul] at hstrict
  have hnonneg : 0 ≤ star x ⬝ᵥ x := dotProduct_star_self_nonneg x
  by_contra h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hnonneg)) hstrict

theorem rational_scalar_pos {A W : Type*} [Ring A] [Algebra ℚ A]
    [Fintype W] [DecidableEq W] (b : Module.Basis W ℚ A)
    (weight : W → ℚ) (hpos : ∀ w, 0 < weight w)
    (d : A) (hd : IsUnit d)
    (hself : star (regularMatrix (b.baseChange ℝ) (fun w => (weight w : ℝ))
      (fun w => by exact_mod_cast hpos w) ((1 : ℝ) ⊗ₜ[ℚ] d)) =
      regularMatrix (b.baseChange ℝ) (fun w => (weight w : ℝ))
        (fun w => by exact_mod_cast hpos w) ((1 : ℝ) ⊗ₜ[ℚ] d))
    (v : A) (hv : v ≠ 0) (c : ℚ) (hsquare : d * d * v = c • v) :
    0 < c := by
  let j : A →ₐ[ℚ] ℝ ⊗[ℚ] A := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (RingHom.injective (algebraMap ℚ ℝ))
  have hv' : j v ≠ 0 := fun h => hv (hj (h.trans (map_zero j).symm))
  have hsquare' : j d * j d * j v = (c : ℝ) • j v := by
    rw [← map_mul, ← map_mul, hsquare, map_smul]
    exact (IsScalarTower.algebraMap_smul ℝ c (j v)).symm
  have h := scalar_pos (b.baseChange ℝ) (fun w => (weight w : ℝ))
    (fun w => by exact_mod_cast hpos w) (j d) (hd.map j)
    hself (j v) hv' (c : ℝ) hsquare'
  exact_mod_cast h

end Feit.PositiveRegularSquareR13
