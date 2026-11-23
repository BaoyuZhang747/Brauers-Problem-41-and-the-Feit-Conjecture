import Feit.E7A7OriginalFrobeniusDefectR44
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Literal same-torus node-two calculation. Universal coroot evaluation
and the two original coordinate vectors derive s^2=z; the two Frobenius
defects then reuse the checked R44 arithmetic. The longest representative
is used only through its torus inversion, never an order-two assertion. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A7OriginalTorusParameterR50

def twiceOmega2 : Fin 7 → ℕ := ![4, 7, 8, 12, 9, 6, 3]
def twiceOmega7 : Fin 7 → ℕ := ![2, 3, 4, 6, 5, 4, 3]
def halfDifference : Fin 7 → ℕ := ![1, 2, 2, 3, 2, 1, 0]

theorem original_coordinate_parity (j : Fin 7) :
    twiceOmega2 j = twiceOmega7 j + 2 * halfDifference j := by
  fin_cases j <;> decide

theorem original_coordinate_square {U : Type*} [Group U]
    (i eps : U) (hi : i ^ 2 = eps) (heps : eps ^ 2 = 1) :
    (fun j : Fin 7 => i ^ twiceOmega2 j) ^ 2 =
      (fun j : Fin 7 => eps ^ twiceOmega7 j) := by
  funext j
  change (i ^ twiceOmega2 j) ^ 2 = eps ^ twiceOmega7 j
  calc
    (i ^ twiceOmega2 j) ^ 2 = (i ^ 2) ^ twiceOmega2 j := by
      simp only [← pow_mul, Nat.mul_comm]
    _ = eps ^ twiceOmega2 j := by rw [hi]
    _ = eps ^ twiceOmega7 j := by
      rw [original_coordinate_parity, pow_add, pow_mul, heps, one_pow, mul_one]

theorem original_parameter_square_and_central_involution
    {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 7 → U) →* G)
    (i eps : U) (hi : i ^ 2 = eps) (heps : eps ^ 2 = 1) :
    (evaluate (fun j => i ^ twiceOmega2 j)) ^ 2 =
      evaluate (fun j => eps ^ twiceOmega7 j) ∧
    (evaluate (fun j => eps ^ twiceOmega7 j)) ^ 2 = 1 := by
  constructor
  · rw [← map_pow, original_coordinate_square i eps hi heps]
  · rw [← map_pow]
    have hc : (fun j : Fin 7 => eps ^ twiceOmega7 j) ^ 2 = 1 := by
      funext j
      change (eps ^ twiceOmega7 j) ^ 2 = 1
      calc
        (eps ^ twiceOmega7 j) ^ 2 = (eps ^ 2) ^ twiceOmega7 j := by
          simp only [← pow_mul, Nat.mul_comm]
        _ = 1 := by rw [heps, one_pow]
    rw [hc, map_one]

theorem original_both_frobenius_defects
    {U G : Type*} [Group U] [Group G]
    (evaluate : (Fin 7 → U) →* G)
    (i eps : U) (hi : i ^ 2 = eps) (heps : eps ^ 2 = 1)
    (F : G →* G) (q : ℕ) (hq : Odd q)
    (hF : ∀ t : Fin 7 → U, F (evaluate t) = evaluate (t ^ q))
    (n0 : G) (hn0 : ∀ t : Fin 7 → U,
      n0 * evaluate t * n0⁻¹ = evaluate t⁻¹) :
    F (evaluate (fun j => i ^ twiceOmega2 j)) =
      evaluate (fun j => i ^ twiceOmega2 j) *
        (evaluate (fun j => eps ^ twiceOmega7 j)) ^ ((q - 1) / 2) ∧
    n0 * F (evaluate (fun j => i ^ twiceOmega2 j)) * n0⁻¹ =
      evaluate (fun j => i ^ twiceOmega2 j) *
        (evaluate (fun j => eps ^ twiceOmega7 j)) ^ ((q + 1) / 2) := by
  obtain ⟨hs, hz⟩ := original_parameter_square_and_central_involution evaluate i eps hi heps
  have hFs : F (evaluate (fun j => i ^ twiceOmega2 j)) =
      (evaluate (fun j => i ^ twiceOmega2 j)) ^ q := by rw [hF, map_pow]
  have hn : n0 * evaluate (fun j => i ^ twiceOmega2 j) * n0⁻¹ =
      (evaluate (fun j => i ^ twiceOmega2 j))⁻¹ := by rw [hn0, map_inv]
  exact ⟨E7A7OriginalFrobeniusDefectR44.split_defect F _ _ q hq hs hFs,
    E7A7OriginalFrobeniusDefectR44.unitary_defect F _ _ n0 q hq hs hz hFs hn⟩

set_option pp.maxSteps 20000 in
#check original_coordinate_parity
set_option pp.maxSteps 20000 in
#check original_coordinate_square
set_option pp.maxSteps 20000 in
#check original_parameter_square_and_central_involution
set_option pp.maxSteps 20000 in
#check original_both_frobenius_defects
end Feit.E7A7OriginalTorusParameterR50
