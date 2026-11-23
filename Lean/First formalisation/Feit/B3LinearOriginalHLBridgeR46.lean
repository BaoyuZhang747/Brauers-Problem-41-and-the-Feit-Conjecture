import Feit.B3LinearOriginalFieldRangesR46

/-! Exact remaining operator specializations of Howlett--Lehrer in B3.
J=q^6 B_r is not the source's T_r=q^3 B_r. The source B_r-square gives
J-square. The original two-coset decomposition H+HJ passes to H+HC using
the actual longest-word unit in the SAME matrix factor; neither a corrected
support decomposition nor its independence is an independent cited theorem.
The three normalization scalars use Q,Q(sqrt(q)),Q respectively. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalHLBridgeR46
open B3LinearCrossedOperatorsR46 E6FullTwistNormalizationR43

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem normalized_J_square (q : K) (hq : q ≠ 0) (Br : A)
    (hBr : Br ^ 2 = (q ^ 6)⁻¹ • (1 : A)) :
    (q ^ 6 • Br) ^ 2 = q ^ 6 • (1 : A) := by
  rw [smul_pow,hBr,smul_smul,pow_two,mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 6 hq),mul_one]

section Support
variable {n : Type*} [Fintype n] [DecidableEq n]
  (eta : Matrix n n K →ₐ[K] A) (a b j : Aˣ) (D : (Matrix n n K)ˣ)
  (hD : Units.map eta.toMonoidHom D = longest a b)

include hD in
theorem longest_times_corrected :
    eta (D : Matrix n n K) * ((corrected a b j : Aˣ) : A) = (j : A) := by
  have hu : Units.map eta.toMonoidHom D * corrected a b j = j := by
    rw [hD,corrected,mul_inv_cancel_left]
  exact congrArg (fun u : Aˣ => (u : A)) hu

include hD in
theorem inverse_longest_times_J :
    eta ((D⁻¹ : (Matrix n n K)ˣ) : Matrix n n K) * (j : A) =
      ((corrected a b j : Aˣ) : A) := by
  have hu : Units.map eta.toMonoidHom D⁻¹ * j = corrected a b j := by
    rw [map_inv,hD]
    rfl
  exact congrArg (fun u : Aˣ => (u : A)) hu

include hD in
theorem corrected_span
    (hspan : ∀ x : A, ∃ M N : Matrix n n K, x = eta M + eta N * (j : A)) (x : A) :
    ∃ M N : Matrix n n K, x = eta M + eta N * ((corrected a b j : Aˣ) : A) := by
  obtain ⟨M,N,hx⟩ := hspan x
  refine ⟨M,N * (D : Matrix n n K),?_⟩
  rw [map_mul,mul_assoc,longest_times_corrected eta a b j D hD]
  exact hx

include hD in
theorem corrected_independent
    (hind : ∀ M N : Matrix n n K, eta M + eta N * (j : A) = 0 → M=0 ∧ N=0)
    (M N : Matrix n n K)
    (h : eta M + eta N * ((corrected a b j : Aˣ) : A) = 0) : M=0 ∧ N=0 := by
  have hraw : eta M + eta (N * ((D⁻¹ : (Matrix n n K)ˣ) : Matrix n n K)) * (j : A) = 0 := by
    rw [map_mul,mul_assoc,inverse_longest_times_J eta a b j D hD]
    exact h
  obtain ⟨hM,hN⟩ := hind M _ hraw
  have hn := congrArg (fun Z : Matrix n n K => Z * (D : Matrix n n K)) hN
  refine ⟨hM,?_⟩
  simpa only [mul_assoc,Units.inv_mul,mul_one,zero_mul] using hn

end Support

theorem first_parameter_square (q : ℚ) :
    (1 : ℚ) ^ 2 = q ^ residualExponent 0 := by
  simp [residualExponent,B3LinearA2FullTwistR46.exponent]

theorem last_parameter_square (q : ℚ) :
    (q ^ 3) ^ 2 = q ^ residualExponent 2 := by
  simp [residualExponent,B3LinearA2FullTwistR46.exponent,← pow_mul]

theorem hook_parameter_square (q : ℕ) :
    quadraticScalar q 1 ^ 2 = (q : quadraticField q) ^ residualExponent 1 := by
  simpa [residualExponent,B3LinearA2FullTwistR46.exponent] using quadraticScalar_square q 1

theorem signed_parameter_square (t q : K) (shape : Fin 3)
    (ht : t ^ 2 = q ^ residualExponent shape) :
    (-t) ^ 2 = q ^ residualExponent shape := by simpa only [neg_sq] using ht

end Feit.B3LinearOriginalHLBridgeR46
