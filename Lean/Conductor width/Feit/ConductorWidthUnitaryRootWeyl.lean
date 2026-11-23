import Feit.ConductorWidthUnitaryRoot

/-! The hyperbolic Weyl word and its diagonal square are explicit products
of long-root conjugates. Their entries are checked in the original field. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2
variable (q : ℕ) [Fact q.Prime]

theorem frob_neg_inv_anti : frob q (-(anti q)⁻¹) = -(-(anti q)⁻¹) := by
  simp only [map_neg, map_inv₀, frob_anti, inv_neg, neg_neg]

def longWeyl (hq : Admissible q) : reversingSU3 q :=
  rootElement q hq (anti q) (frob_anti q) *
    (weylElement q * rootElement q hq (-(anti q)⁻¹) (frob_neg_inv_anti q) *
      (weylElement q)⁻¹) * rootElement q hq (anti q) (frob_anti q)

theorem longWeyl_matrix (hq : Admissible q) :
    (longWeyl q hq).val.val =
      !![0, 0, anti q; 0, 1, 0; -(anti q)⁻¹, 0, 0] := by
  change (rootElement q hq (anti q) (frob_anti q)).val.val *
    ((weylUnit q).val *
      (rootElement q hq (-(anti q)⁻¹) (frob_neg_inv_anti q)).val.val *
      (weylUnit q).inv) * (rootElement q hq (anti q) (frob_anti q)).val.val = _
  rw [rootElement_matrix, rootElement_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylUnit, weylMatrix, Matrix.mul_apply, Fin.sum_univ_three, anti_ne_zero]

theorem longWeyl_mem (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N) :
    longWeyl q hq ∈ N := by
  exact N.mul_mem (N.mul_mem
    (normal_contains_root q hq N hc _ _)
    (Subgroup.Normal.conj_mem inferInstance _
      (normal_contains_root q hq N hc _ _) _))
    (normal_contains_root q hq N hc _ _)

def signElement (hq : Admissible q) : reversingSU3 q := longWeyl q hq ^ 2

theorem signElement_matrix (hq : Admissible q) :
    (signElement q hq).val.val = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  change (longWeyl q hq).val.val ^ 2 = _
  rw [longWeyl_matrix, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, anti_ne_zero]

theorem signElement_inv (hq : Admissible q) :
    (signElement q hq)⁻¹ = signElement q hq := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  apply Units.ext
  change (signElement q hq).val.val * (signElement q hq).val.val = 1
  rw [signElement_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem signElement_mem (hq : Admissible q)
    (N : Subgroup (reversingSU3 q)) [N.Normal]
    (hc : reversingHeisenberg q hq (centralGenerator q).val ∈ N) :
    signElement q hq ∈ N :=
  N.pow_mem (longWeyl_mem q hq N hc) 2

end Feit.ConductorWidthUnitaryHeisenberg
