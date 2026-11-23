import Feit.CocharacterPolynomialFiltrationR3
import Feit.CenteredScalarTorusFrobeniusR3

/-! Signed inverse-transpose Frobenius preserves the actual centered
cocharacter and positive filtration. Reversal negates the integer weights;
this cancels the inverse in inverse-transpose, so the resulting cocharacter
parameter is sigma(t), with no negative exponent remaining. The coefficient
automorphism need not have order two. -/

noncomputable section
namespace Feit.CenteredUnitaryCocharacterR3
open CenteredJordanSumR2 CenteredStringHermitianR2 WeightedReversalHermitianR2
open IntegerWeightCocharacterR3 CenteredScalarTorusFrobeniusR3
open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable {K S : Type*} [Field K] [Fintype S] [DecidableEq S]
    (lengths : S → ℕ) (c : Index lengths → K) (hc : ∀ i, c i ≠ 0)
    (σ : K ≃+* K)

def signedAdjoint (x : Matrix (Index lengths) (Index lengths) K) :
    Matrix (Index lengths) (Index lengths) K :=
  (formUnit lengths c hc).inv * (x.map σ).transpose * (formUnit lengths c hc).val

theorem signedAdjoint_apply (x : Matrix (Index lengths) (Index lengths) K) (i j : Index lengths) :
    signedAdjoint lengths c hc σ x i j =
      (c (reversal lengths i))⁻¹ * σ (x (reversal lengths j) (reversal lengths i)) *
        c (reversal lengths j) := by
  have h := adjoint_apply (AlgEquiv.refl : K ≃ₐ[K] K) (reversal lengths) c
    (reversal_involutive lengths) (x.map σ) i j
  simpa only [adjoint, AlgEquiv.coe_refl, Matrix.map_id, Matrix.map_apply,
    id_eq, signedAdjoint, formUnit] using h

theorem signedAdjoint_one : signedAdjoint lengths c hc σ 1 = 1 := by
  unfold signedAdjoint
  change (formUnit lengths c hc).inv * (σ.mapMatrix 1).transpose *
    (formUnit lengths c hc).val = 1
  rw [map_one, Matrix.transpose_one, mul_one]
  exact (formUnit lengths c hc).inv_val

theorem signedAdjoint_sub (x y : Matrix (Index lengths) (Index lengths) K) :
    signedAdjoint lengths c hc σ (x - y) =
      signedAdjoint lengths c hc σ x - signedAdjoint lengths c hc σ y := by
  ext i j
  simp only [signedAdjoint_apply, Matrix.sub_apply, map_sub, mul_sub, sub_mul]

theorem signedAdjoint_mem_filtration_iff (a : ℤ)
    (x : Matrix (Index lengths) (Index lengths) K) :
    signedAdjoint lengths c hc σ x ∈ filtration K (weights lengths) a ↔
      x ∈ filtration K (weights lengths) a := by
  constructor
  · intro h i j hij
    have hr : weights lengths (reversal lengths j) - weights lengths (reversal lengths i) < a := by
      rw [weights_reversal, weights_reversal]
      omega
    have he := h (reversal lengths j) (reversal lengths i) hr
    rw [signedAdjoint_apply, reversal_involutive, reversal_involutive] at he
    have hz : σ (x i j) = 0 := by
      rcases mul_eq_zero.mp he with h | h
      · exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (hc j))
      · exact False.elim (hc i h)
    exact σ.injective (hz.trans σ.map_zero.symm)
  · intro h i j hij
    rw [signedAdjoint_apply]
    have hr : weights lengths (reversal lengths j) - weights lengths (reversal lengths i) < a := by
      rw [weights_reversal, weights_reversal]
      omega
    rw [h _ _ hr, map_zero, mul_zero, zero_mul]

theorem twisted_cocharacter (t : Kˣ) :
    MatrixGraphFrobeniusR3.twisted σ (formUnit lengths c hc)
      (cocharacter K (weights lengths) t) =
        cocharacter K (weights lengths) (Units.mapEquiv σ.toMulEquiv t) := by
  apply Units.ext
  change signedAdjoint lengths c hc σ (cocharacter K (weights lengths) t).inv = _
  ext i j
  rw [signedAdjoint_apply]
  change (c (reversal lengths i))⁻¹ *
      σ (Matrix.diagonal (fun r => (((t ^ weights lengths r)⁻¹ : Kˣ) : K))
        (reversal lengths j) (reversal lengths i)) * c (reversal lengths j) =
    Matrix.diagonal (fun r => (((Units.mapEquiv σ.toMulEquiv t) ^ weights lengths r : Kˣ) : K)) i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, weights_reversal,
      zpow_neg, inv_inv, Units.val_zpow_eq_zpow_val, map_zpow₀]
    change (c (reversal lengths i))⁻¹ * (σ (t : K)) ^ weights lengths i *
      c (reversal lengths i) = (σ (t : K)) ^ weights lengths i
    field_simp [hc (reversal lengths i)]
  · have hr : reversal lengths j ≠ reversal lengths i := by
      intro h
      exact hij ((reversal lengths).injective h).symm
    simp only [Matrix.diagonal_apply_ne _ hr,
      Matrix.diagonal_apply_ne _ hij, map_zero, mul_zero, zero_mul]

theorem twisted_mem_unitSubgroup_iff (a : ℤ) (ha : 0 < a)
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    MatrixGraphFrobeniusR3.twisted σ (formUnit lengths c hc) u ∈
        unitSubgroup K (weights lengths) a ha ↔
      u ∈ unitSubgroup K (weights lengths) a ha := by
  have he : (MatrixGraphFrobeniusR3.twisted σ (formUnit lengths c hc) u).val - 1 =
      signedAdjoint lengths c hc σ ((u⁻¹).val - 1) := by
    rw [signedAdjoint_sub, signedAdjoint_one]
    rfl
  rw [mem_unitSubgroup, he, signedAdjoint_mem_filtration_iff]
  change u⁻¹ ∈ unitSubgroup K (weights lengths) a ha ↔
    u ∈ unitSubgroup K (weights lengths) a ha
  exact (unitSubgroup K (weights lengths) a ha).inv_mem_iff

/-- The actual Laurent polynomial-order definition is stable under the
signed ambient Frobenius, independently of finite-field point evaluation. -/
theorem twisted_polynomial_order_iff (a : ℕ) (ha : 0 < (a : ℤ))
    (u : (Matrix (Index lengths) (Index lengths) K)ˣ) :
    CocharacterPolynomialFiltrationR3.HasPolynomialOrder K (weights lengths) a
        ((MatrixGraphFrobeniusR3.twisted σ (formUnit lengths c hc) u).val - 1) ↔
      CocharacterPolynomialFiltrationR3.HasPolynomialOrder K (weights lengths) a (u.val - 1) := by
  rw [← CocharacterPolynomialFiltrationR3.mem_unitSubgroup_iff K (weights lengths) a ha,
    ← CocharacterPolynomialFiltrationR3.mem_unitSubgroup_iff K (weights lengths) a ha]
  exact twisted_mem_unitSubgroup_iff lengths c hc σ a ha u

end Feit.CenteredUnitaryCocharacterR3
