import Feit.MatrixGraphFrobeniusR3
import Feit.WeightedUnipotentSpecialLinearR2

/-! Literal coefficient automorphisms on SL and the actual weighted
unipotent subgroups, including their commuting inclusion into SL. -/

noncomputable section
namespace Feit.LinearCoefficientAutomorphismsR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2 WeightedUnipotentSpecialLinearR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def specialLinear (σ : K ≃+* K) : MulAut (Matrix.SpecialLinearGroup n K) where
  toFun := Matrix.SpecialLinearGroup.map σ.toRingHom
  invFun := Matrix.SpecialLinearGroup.map σ.symm.toRingHom
  left_inv u := by
    apply Subtype.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv u := by
    apply Subtype.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' u v := (Matrix.SpecialLinearGroup.map σ.toRingHom).map_mul u v

@[simp] theorem specialLinear_val (σ : K ≃+* K) (u : Matrix.SpecialLinearGroup n K) :
    (specialLinear σ u : Matrix n n K) = (u : Matrix n n K).map σ := rfl

theorem map_mem_filtration_iff (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (X : Matrix n n K) :
    X.map σ ∈ filtration K w a ↔ X ∈ filtration K w a := by
  constructor
  · intro h i j hij
    exact σ.injective ((h i j hij).trans σ.map_zero.symm)
  · intro h i j hij
    change σ (X i j) = 0
    rw [h i j hij, map_zero]

theorem coefficients_mem_iff (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : (Matrix n n K)ˣ) :
    MatrixGraphFrobeniusR3.coefficients σ u ∈ unitSubgroup K w a ha ↔
      u ∈ unitSubgroup K w a ha := by
  rw [mem_unitSubgroup, mem_unitSubgroup]
  change u.val.map σ - 1 ∈ filtration K w a ↔ _
  have he : (u.val - 1).map σ = u.val.map σ - 1 := map_sub σ.mapMatrix _ _ |>.trans
    (congrArg (u.val.map σ - ·) (map_one σ.mapMatrix))
  rw [← he]
  exact map_mem_filtration_iff σ w a (u.val - 1)

def filtration (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (ha : 0 < a) :
    MulAut (unitSubgroup K w a ha) where
  toFun u := ⟨MatrixGraphFrobeniusR3.coefficients σ u.val,
    (coefficients_mem_iff σ w a ha u.val).mpr u.property⟩
  invFun u := ⟨MatrixGraphFrobeniusR3.coefficients σ.symm u.val,
    (coefficients_mem_iff σ.symm w a ha u.val).mpr u.property⟩
  left_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv u := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' u v := by
    apply Subtype.ext
    exact map_mul (MatrixGraphFrobeniusR3.coefficients σ) u.val v.val

@[simp] theorem filtration_val (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) :
    (filtration σ w a ha u).val.val = u.val.val.map σ := rfl

/-- The coefficient action on U_a is the restriction of the actual SL
automorphism through the already proved matrix inclusion. -/
theorem specialLinear_inclusion (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (u : unitSubgroup K w a ha) :
    toSpecialLinear w a ha (filtration σ w a ha u) = specialLinear σ (toSpecialLinear w a ha u) := by
  apply Subtype.ext
  rfl

theorem specialLinear_mem_iff (σ : K ≃+* K) (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (g : Matrix.SpecialLinearGroup n K) :
    specialLinear σ g ∈ specialLinearSubgroup w a ha ↔ g ∈ specialLinearSubgroup w a ha := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨filtration σ.symm w a ha u, ?_⟩
    rw [specialLinear_inclusion, hu]
    exact (specialLinear σ).symm_apply_apply g
  · rintro ⟨u, rfl⟩
    exact ⟨filtration σ w a ha u, specialLinear_inclusion σ w a ha u⟩

end Feit.LinearCoefficientAutomorphismsR3
