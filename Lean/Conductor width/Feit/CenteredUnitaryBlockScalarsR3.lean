import Feit.CenteredBlockScalarCentralizerR3
import Feit.CenteredUnitaryCayleyR2

/-! Actual block-scalar rational unitary equations for the source's signed
Hermitian form. The alternating anti-diagonal coefficients cancel in the
adjoint of each scalar block; the remaining condition is the literal
quadratic-field norm-one equation. No algebraic-torus claim is made. -/

noncomputable section
namespace Feit.CenteredUnitaryBlockScalarsR3
open CenteredBlockScalarCentralizerR3 CenteredUnitaryCayleyR2 CenteredStringHermitianR2
open QuadraticFiniteFieldTraceOneR2 WeightedReversalHermitianR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)
    {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The proved signed adjoint acts on literal scalar blocks by q-Frobenius. -/
theorem sourceAdjoint_blockScalar (c : S → K) :
    sourceAdjoint F K hquad lengths (blockScalar lengths c) =
      blockScalar lengths (fun s => sigma F K hquad (c s)) := by
  ext i j
  rw [sourceAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths),
    blockScalar_eq_diagonal, blockScalar_eq_diagonal]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    change (coefficients F K hquad lengths (reversal lengths i))⁻¹ *
      sigma F K hquad (c i.1) * coefficients F K hquad lengths (reversal lengths i) =
        sigma F K hquad (c i.1)
    rw [mul_right_comm, inv_mul_cancel₀ (coefficients_ne_zero F K hquad lengths _), one_mul]
  · have hrev : reversal lengths j ≠ reversal lengths i := by
      intro h
      exact hij ((reversal lengths).injective h).symm
    rw [Matrix.diagonal_apply_ne _ hrev, Matrix.diagonal_apply_ne _ hij,
      map_zero, mul_zero, zero_mul]

/-- With no empty strings, unitary scalar blocks are exactly norm-one scalars. -/
theorem isHUnitary_blockScalar_iff (hp : ∀ s, 0 < lengths s) (c : S → K) :
    IsHUnitary F K hquad lengths (blockScalar lengths c) ↔
      ∀ s, sigma F K hquad (c s) * c s = 1 := by
  unfold IsHUnitary
  rw [sourceAdjoint_blockScalar, ← blockScalar_mul, ← blockScalar_mul,
    ← blockScalar_one (K := K) lengths]
  constructor
  · intro h s
    exact congrFun (blockScalar_injective lengths hp h.1) s
  · intro h
    have he : (fun s => sigma F K hquad (c s)) * c = (1 : S → K) := funext h
    exact ⟨congrArg (blockScalar lengths) he,
      congrArg (blockScalar lengths) ((mul_comm _ _).trans he)⟩

/-- Every resulting scalar is genuinely nonzero, with explicit inverse its conjugate. -/
theorem scalar_ne_zero_of_unitary (hp : ∀ s, 0 < lengths s) (c : S → K)
    (hc : IsHUnitary F K hquad lengths (blockScalar lengths c)) (s : S) : c s ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((isHUnitary_blockScalar_iff F K hquad lengths hp c).mp hc s)

/-- Literal rational-point centralizer characterization in the distinct-string case. -/
theorem grade_zero_unitary_centralizer_iff (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (x : SourceMatrix K lengths) :
    (x ∈ MatrixWeightTracePairingR2.grade K (CenteredJordanSumR2.weights lengths) 0 ∧
      CenteredJordanSumR2.shiftOperator lengths K * x = x * CenteredJordanSumR2.shiftOperator lengths K ∧
      IsHUnitary F K hquad lengths x) ↔
      ∃ c : S → K, x = blockScalar lengths c ∧ ∀ s, sigma F K hquad (c s) * c s = 1 := by
  constructor
  · rintro ⟨hg, hc, hu⟩
    obtain ⟨c, rfl⟩ := (mem_grade_and_commutes_iff lengths hl x).mp ⟨hg, hc⟩
    exact ⟨c, rfl, (isHUnitary_blockScalar_iff F K hquad lengths hp c).mp hu⟩
  · rintro ⟨c, rfl, hc⟩
    exact ⟨blockScalar_mem_grade lengths c, blockScalar_commutes lengths c,
      (isHUnitary_blockScalar_iff F K hquad lengths hp c).mpr hc⟩

end Feit.CenteredUnitaryBlockScalarsR3
