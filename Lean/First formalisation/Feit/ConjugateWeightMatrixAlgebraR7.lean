import Feit.WeightedZeroGradeUnitsR3
import Feit.MatrixPermutationConjugationR3
import Feit.MatrixGraphFrobeniusR3

/-! The actual conjugated block MATRIX ALGEBRA, including singular matrices.
Its coefficient stability follows from the original Lang matrix equation and
preservation of the weight fibres. Thus no finite-point density is used. -/

noncomputable section
namespace Feit.ConjugateWeightMatrixAlgebraR7
open Matrix WeightedZeroGradeBlocksR3 MatrixWeightTracePairingR2
open MatrixPermutationConjugationR3 MatrixGraphFrobeniusR3

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I K)

def inner : Matrix I I K ≃ₐ[K] Matrix I I K where
  toFun X := h.val * X * h.inv
  invFun X := h.inv * X * h.val
  left_inv X := by
    change h.inv * (h.val * X * h.inv) * h.val = X
    calc
      _ = (h.inv*h.val)*X*(h.inv*h.val) := by simp only [mul_assoc]
      _ = X := by rw [h.inv_val]; simp
  right_inv X := by
    change h.val * (h.inv * X * h.val) * h.inv = X
    calc
      _ = (h.val*h.inv)*X*(h.val*h.inv) := by simp only [mul_assoc]
      _ = X := by rw [h.val_inv]; simp
  map_mul' X Y := by
    calc
      h.val * (X*Y) * h.inv = h.val*X*(h.inv*h.val)*Y*h.inv := by
        rw [h.inv_val]; simp only [mul_one, mul_assoc]
      _ = (h.val*X*h.inv)*(h.val*Y*h.inv) := by simp only [mul_assoc]
  map_add' X Y := by simp only [mul_add, add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      h.val_inv]

theorem inner_apply (X : Matrix I I K) : inner K I h X = h.val*X*h.inv := rfl

def conjugateAlgebra : Subalgebra K (Matrix I I K) :=
  (zeroGrade w K).map (inner K I h).toAlgHom

theorem mem_conjugateAlgebra (X : Matrix I I K) :
    X ∈ conjugateAlgebra K I w h ↔ (inner K I h).symm X ∈ zeroGrade w K := by
  constructor
  · rintro ⟨Y, hY, rfl⟩
    change Y ∈ zeroGrade w K at hY
    change (inner K I h).symm (inner K I h Y) ∈ zeroGrade w K
    rw [AlgEquiv.symm_apply_apply]
    exact hY
  · intro hX
    refine ⟨(inner K I h).symm X, hX, ?_⟩
    exact (inner K I h).apply_symm_apply X

theorem coefficients_zeroGrade (sigma : K ≃+* K) (X : Matrix I I K)
    (hX : X ∈ zeroGrade w K) : X.map sigma ∈ zeroGrade w K := by
  intro i j hij
  change sigma (X i j) = 0
  rw [hX i j hij, map_zero]

theorem reindex_zeroGrade (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (X : Matrix I I K) (hX : X ∈ zeroGrade w K) :
    Matrix.reindex e e X ∈ zeroGrade w K := by
  intro i j hij
  change X (e.symm i) (e.symm j) = 0
  apply hX
  intro hx
  apply hij
  apply sub_eq_zero.mpr
  simpa only [Equiv.apply_symm_apply] using (he (e.symm i) (e.symm j)).mpr
    (sub_eq_zero.mp hx)

theorem coefficients_inner (sigma : K ≃+* K) (e : Equiv.Perm I)
    (hh : coefficients sigma h = h * permutationUnit K e) (X : Matrix I I K) :
    (inner K I h X).map sigma = inner K I h (Matrix.reindex e e (X.map sigma)) := by
  have hv := congrArg Units.val hh
  have hi := congrArg (fun u : GeneralLinearGroup I K => u.inv) hh
  change h.val.map sigma = h.val * (permutationUnit K e).val at hv
  change h.inv.map sigma = (permutationUnit K e).inv * h.inv at hi
  rw [inner_apply, inner_apply, Matrix.map_mul, Matrix.map_mul, hv, hi,
    reindex_eq_conjugation]
  simp only [mul_assoc]
  rfl

theorem coefficients_conjugateAlgebra (sigma : K ≃+* K) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (hh : coefficients sigma h = h * permutationUnit K e)
    (X : Matrix I I K) (hX : X ∈ conjugateAlgebra K I w h) :
    X.map sigma ∈ conjugateAlgebra K I w h := by
  obtain ⟨Y, hY, rfl⟩ := hX
  change (inner K I h Y).map sigma ∈ conjugateAlgebra K I w h
  rw [coefficients_inner K I h sigma e hh]
  exact ⟨_, reindex_zeroGrade K I w e he _ (coefficients_zeroGrade K I w sigma Y hY), rfl⟩

theorem units_mem_iff (g : GeneralLinearGroup I K) :
    g.val ∈ conjugateAlgebra K I w h ↔ h⁻¹*g*h ∈
      WeightedZeroGradeUnitsR3.degreeZeroUnits w K := by
  rw [mem_conjugateAlgebra]
  rfl

end Feit.ConjugateWeightMatrixAlgebraR7
