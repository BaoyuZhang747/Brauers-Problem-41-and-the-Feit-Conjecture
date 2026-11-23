import Feit.WeightedTraceFunctionalR2
import Feit.WeightedUnipotentSubgroupsR2
import Feit.FiniteAdditiveCharacterFieldR2
import Feit.ComplementQuotientLines

/-! The literal trace character on the actual second weighted unipotent
subgroup. Products are additive under the trace because their error lies in
filtration four. Nonzero degree-minus-two covectors give exact order p and
the actual cyclotomic value field by matrix-unit and finite-field trace
surjectivity. No character, homomorphism or order conclusion is assumed. -/

noncomputable section
namespace Feit.WeightedUnipotentTraceCharacterR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 WeightedTraceFunctionalR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

abbrev second (w : n → ℤ) := unitSubgroup K w 2 (by decide)

/-- The actual trace of u-1, with the additive target written multiplicatively. -/
def traceHom (w : n → ℤ) (D : Matrix n n K) (hD : D ∈ grade K w (-2)) :
    second (K := K) w →* Multiplicative K where
  toFun u := Multiplicative.ofAdd (traceAgainst D ((u.val : Matrix n n K) - 1))
  map_one' := by
    apply Multiplicative.toAdd.injective
    change traceAgainst D ((1 : Matrix n n K) - 1) = 0
    simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change traceAgainst D (((u.val * v.val : (Matrix n n K)ˣ) : Matrix n n K) - 1) =
      traceAgainst D ((u.val : Matrix n n K) - 1) +
        traceAgainst D ((v.val : Matrix n n K) - 1)
    rw [mul_sub_one_identity, map_add, map_add]
    have hzero := traceAgainst_eq_zero_of_filtration w (-2) 4 (by decide) D
      (((u.val : Matrix n n K) - 1) * ((v.val : Matrix n n K) - 1)) hD
      (mul_mem_filtration w 2 2 _ _ u.property v.property)
    rw [hzero, add_zero]

@[simp] theorem traceHom_apply (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : second (K := K) w) :
    (traceHom w D hD u).toAdd = Matrix.trace (D * ((u.val : Matrix n n K) - 1)) := rfl

theorem traceHom_surjective (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (hD0 : D ≠ 0) :
    Function.Surjective (traceHom w D hD) := by
  intro c
  obtain ⟨X, hX, h⟩ := exists_filtration_trace_eq w (-2) 2 (by decide) D hD hD0 c.toAdd
  refine ⟨oneAddEquiv K w 2 (by decide) ⟨X, hX⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  change traceAgainst D ((oneAddUnit w 2 (by decide) X hX : Matrix n n K) - 1) = c.toAdd
  simpa only [oneAddUnit_val, add_sub_cancel_left] using h

theorem traceHom_eq_one_of_third (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : second (K := K) w)
    (hu : (u.val : Matrix n n K) - 1 ∈ filtration K w 3) :
    traceHom w D hD u = 1 := by
  apply Multiplicative.toAdd.injective
  exact traceAgainst_eq_zero_of_filtration w (-2) 3 (by decide) D _ hD hu

variable (p : ℕ) [Fact p.Prime] [Finite K] [Algebra (ZMod p) K]

/-- The fixed prime-field exponential character after the actual finite-field
trace and the original matrix trace. -/
def theta (w : n → ℤ) (D : Matrix n n K) (hD : D ∈ grade K w (-2)) :
    second (K := K) w →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p K).comp (traceHom w D hD)

omit [Finite K] in
@[simp] theorem theta_apply (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : second (K := K) w) :
    (theta p w D hD u : ℂ) = FiniteAdditiveCharacterFieldR2.primeCharacter p
      (Algebra.trace (ZMod p) K (Matrix.trace (D * ((u.val : Matrix n n K) - 1)))) := by
  change (FiniteAdditiveCharacterFieldR2.linearCharacter p
    (Algebra.trace (ZMod p) K) (traceHom w D hD u) : ℂ) = _
  rw [FiniteAdditiveCharacterFieldR2.linearCharacter_apply]
  rfl

omit [Finite K] in
theorem theta_eq_one_of_third (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (u : second (K := K) w)
    (hu : (u.val : Matrix n n K) - 1 ∈ filtration K w 3) :
    theta p w D hD u = 1 := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p K (traceHom w D hD u) = 1
  rw [traceHom_eq_one_of_third w D hD u hu, map_one]

theorem theta_order (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (hD0 : D ≠ 0) : orderOf (theta p w D hD) = p := by
  unfold theta
  rw [ComplementQuotientLines.orderOf_comp_of_surjective _ (traceHom_surjective w D hD hD0),
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter_order]

theorem theta_field (w : n → ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w (-2)) (hD0 : D ≠ 0) :
    characterField (fun u => (theta p w D hD u : ℂ)) = cyclotomicField p := by
  change characterField ((fun c : Multiplicative K =>
    (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p K c : ℂ)) ∘ traceHom w D hD) = _
  rw [characterField_comp_eq_of_surjective _ _ (traceHom_surjective w D hD hD0),
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter_field]

end Feit.WeightedUnipotentTraceCharacterR2
