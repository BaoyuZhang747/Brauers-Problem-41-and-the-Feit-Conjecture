import Feit.OddDOriginalOrthogonalOddChainsR58
import Feit.WeightedUnipotentTraceCharacterR2

/-! Trace duality on the SAME odd-chain orthogonal group.
The literal lowering matrix and identity-coefficient adjoint construct skew
degree-two trace witnesses. Cayley gives actual orthogonal points, and the
even original weights identify their trace with the original Cayley trace.
No orthogonal trace-surjectivity or character-field outcome is supplied.

The original rational basis, Spin/radical map and prescribed prime-character
interpretation remain separate. This is not a GL-to-Spin identification. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalOrthogonalTraceR58
open OddDOriginalOrthogonalOddChainsR58 CenteredJordanSumR2 CenteredStringHermitianR2
open WeightedReversalHermitianR2 MatrixWeightTracePairingR2
open WeightedMatrixFiltrationR2 WeightedTraceFunctionalR2
open WeightedUnipotentSubgroupsR2 AllCharacteristicCayleyR2

variable {S F : Type*} [Fintype S] [DecidableEq S] [Field F]
  (lengths : S → ℕ) (a : S → F)

private theorem coefficient_nonzero (ha : ∀ s, a s ≠ 0) (i : Index lengths) :
    coefficient lengths a i ≠ 0 :=
  mul_ne_zero (ha i.1) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem coefficient_step (s : S) (i j : Fin (lengths s))
    (hij : j.val = i.val + 1) :
    coefficient lengths a ⟨s, j⟩ = -coefficient lengths a ⟨s, i⟩ := by
  simp only [coefficient, hij, pow_succ]
  ring

private theorem coefficient_reverse (hodd : ∀ s, Odd (lengths s)) (i : Index lengths) :
    coefficient lengths a (reversal lengths i) = coefficient lengths a i := by
  rcases i with ⟨s, i⟩
  have he : Even (lengths s - 1) := Nat.Odd.sub_odd (hodd s) (by decide : Odd 1)
  have hsum : i.rev.val + i.val = lengths s - 1 := by rw [Fin.val_rev]; omega
  have hp : (-1 : F) ^ i.rev.val * (-1 : F) ^ i.val = 1 := by
    rw [← pow_add, hsum, he.neg_one_pow]
  have hs : (-1 : F) ^ i.val * (-1 : F) ^ i.val = 1 := by
    rw [← mul_pow]; simp
  change a s * (-1 : F) ^ i.rev.val = a s * (-1 : F) ^ i.val
  apply mul_right_cancel₀ (pow_ne_zero i.val (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
  simp only [mul_assoc, hp, hs]

private def adjointLinear : ChainMatrix (F := F) lengths →ₗ[F] ChainMatrix (F := F) lengths where
  toFun := formAdjoint lengths a
  map_add' := adjoint_add _ _ _
  map_smul' := adjoint_smul (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
    (coefficient lengths a) (reversal_involutive lengths)

private theorem adjoint_twice (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (X : ChainMatrix (F := F) lengths) :
    formAdjoint lengths a (formAdjoint lengths a X) = X :=
  adjoint_involutive _ _ _ (reversal_involutive lengths)
    (coefficient_nonzero lengths a ha) (fun _ => rfl)
    (fun i => (coefficient_reverse lengths a hodd i).symm) X

/-- The same literal lowering matrix is skew for the actual symmetric form. -/
theorem shift_skew (ha : ∀ s, a s ≠ 0) :
    formAdjoint lengths a (shiftOperator lengths F) = -shiftOperator lengths F := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [formAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hst : s = t
  · subst t
    simp only [reversal_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      Matrix.neg_apply, AlgEquiv.coe_refl, id_eq]
    by_cases hij : i.val = j.val + 1
    · have hrev : j.rev.val = i.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_pos hrev, if_pos hij, mul_one]
      rw [coefficient_step lengths a s i.rev j.rev hrev, mul_neg,
        inv_mul_cancel₀ (coefficient_nonzero lengths a ha ⟨s, i.rev⟩)]
    · have hrev : j.rev.val ≠ i.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_neg hrev, if_neg hij, mul_zero, zero_mul, neg_zero]
  · simp only [reversal_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift F (lengths s))
        j.rev i.rev (Ne.symm hst),
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift F (lengths s))
        i j hst, Matrix.neg_apply, AlgEquiv.coe_refl, id_eq,
      mul_zero, zero_mul, neg_zero]

theorem shift_ne_zero (s : S) (hs : 2 ≤ lengths s) : shiftOperator lengths F ≠ 0 := by
  intro h
  have he := congrArg (fun X : ChainMatrix (F := F) lengths =>
    X ⟨s, ⟨1, by omega⟩⟩ ⟨s, ⟨0, by omega⟩⟩) h
  have hz : (1 : F) = 0 := by
    simpa only [shiftOperator, Matrix.blockDiagonal'_apply_eq,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
      if_pos (by rfl : (1 : ℕ) = 0 + 1), ite_true, Matrix.zero_apply] using he
  exact one_ne_zero hz

/-- Project an actual trace witness onto the SAME skew-adjoint grade. -/
theorem exists_skew_trace (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) (t : F) :
    ∃ X : ChainMatrix (F := F) lengths,
      X ∈ grade F (weights lengths) 2 ∧ formAdjoint lengths a X = -X ∧
        traceAgainst (shiftOperator lengths F) X = t := by
  obtain ⟨Z, hZ, ht⟩ := exists_grade_trace_eq (weights lengths) (-2)
    (shiftOperator lengths F) (shiftOperator_mem_grade lengths F)
    (shift_ne_zero lengths s hs) t
  let A := adjointLinear lengths a
  let X := (2 : F)⁻¹ • (Z - A Z)
  have hAZ : A Z ∈ grade F (weights lengths) 2 :=
    adjoint_mem_grade (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
      (coefficient lengths a) (reversal_involutive lengths)
      (weights lengths) (weights_reversal lengths) 2 Z hZ
  have hAA : A (A Z) = Z := adjoint_twice lengths a ha hodd Z
  have htrace : traceAgainst (shiftOperator lengths F) (A Z) =
      -traceAgainst (shiftOperator lengths F) Z := by
    have hc := trace_covariance (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
      (coefficient lengths a) (reversal_involutive lengths)
      (coefficient_nonzero lengths a ha) (shiftOperator lengths F) (A Z)
    change Matrix.trace (shiftOperator lengths F * A Z) =
      Matrix.trace (A (A Z) * formAdjoint lengths a (shiftOperator lengths F)) at hc
    rw [hAA, shift_skew lengths a ha, mul_neg, Matrix.trace_neg,
      Matrix.trace_mul_comm Z (shiftOperator lengths F)] at hc
    exact hc
  refine ⟨X, Submodule.smul_mem _ _ (Submodule.sub_mem _ hZ hAZ), ?_, ?_⟩
  · change A ((2 : F)⁻¹ • (Z - A Z)) = -((2 : F)⁻¹ • (Z - A Z))
    rw [map_smul, map_sub, hAA, ← smul_neg, neg_sub]
  · change traceAgainst (shiftOperator lengths F) ((2 : F)⁻¹ • (Z - A Z)) = t
    rw [map_smul, map_sub, htrace, ht]
    change (2 : F)⁻¹ * (t - -t) = t
    field_simp [htwo]
    ring

private theorem positive_filtered_second (hodd : ∀ s, Odd (lengths s))
    (X : ChainMatrix (F := F) lengths) (hX : X ∈ filtration F (weights lengths) 1) :
    X ∈ filtration F (weights lengths) 2 := by
  intro i j hij
  obtain ⟨m, hm⟩ := hodd i.1
  obtain ⟨n, hn⟩ := hodd j.1
  apply hX i j
  dsimp [weights, CenteredJordanStringsR2.weight] at hij ⊢
  omega

theorem positive_le_second (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd ≤
      WeightedUnipotentTraceCharacterR2.second (K := F) (weights lengths) := by
  intro u hu
  exact positive_filtered_second lengths hodd (u.val - 1) hu.2

private def secondInclusion (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd →*
      WeightedUnipotentTraceCharacterR2.second (K := F) (weights lengths) :=
  Subgroup.inclusion (positive_le_second lengths a ha hodd)

/-- The ordinary trace homomorphism restricted to exactly this orthogonal group. -/
def traceHom (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd →* Multiplicative F :=
  (WeightedUnipotentTraceCharacterR2.traceHom (weights lengths) (shiftOperator lengths F)
    (shiftOperator_mem_grade lengths F)).comp (secondInclusion lengths a ha hodd)

theorem traceHom_apply (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (u : positiveOrthogonal lengths a ha hodd) :
    (traceHom lengths a ha hodd u).toAdd =
      Matrix.trace (shiftOperator lengths F * (u.val.val - 1)) := rfl

private theorem half_sum (htwo : (2 : F) ≠ 0) : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ htwo]

/-- Equality with the SAME normalized forward Cayley trace, not an assumed dictionary. -/
theorem traceHom_cayley (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (u : positiveOrthogonal lengths a ha hodd) :
    (traceHom lengths a ha hodd u).toAdd =
      Matrix.trace (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val) := by
  exact (traceAgainst_eq_of_sub_mem (weights lengths) (-2) 4 (by decide)
    (shiftOperator lengths F) _ _ (shiftOperator_mem_grade lengths F)
    (cayley_sub_mem_filtration _ _ (half_sum htwo) (weights lengths) 2 (by decide)
      u.val.val (positive_filtered_second lengths hodd _ u.property.2))).symm

@[instance_reducible] private def scalarStarRing : StarRing F where
  star := id
  star_involutive := fun _ => rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl

@[instance_reducible] private def formStarRing (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) : StarRing (ChainMatrix (F := F) lengths) where
  star := formAdjoint lengths a
  star_involutive := adjoint_twice lengths a ha hodd
  star_mul := adjoint_mul _ _ _ (reversal_involutive lengths) (coefficient_nonzero lengths a ha)
  star_add := adjoint_add _ _ _

private theorem uncayley_mem_orthogonal (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (X : ChainMatrix (F := F) lengths) (hX : IsNilpotent X)
    (hskew : formAdjoint lengths a X = -X) :
    uncayleyUnit (2 : F)⁻¹ (2 : F)⁻¹ X hX ∈ orthogonal lengths a ha hodd := by
  letI := scalarStarRing (F := F)
  letI := formStarRing lengths a ha hodd
  letI : Star (ChainMatrix (F := F) lengths) := ⟨formAdjoint lengths a⟩
  letI : StarModule F (ChainMatrix (F := F) lengths) :=
    ⟨adjoint_smul (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
      (coefficient lengths a) (reversal_involutive lengths)⟩
  have hu := StarCayleyR2.uncayley_mem_unitary (2 : F)⁻¹ X hX hskew
  have hh := hu.1
  change formAdjoint lengths a (uncayley (2 : F)⁻¹ (2 : F)⁻¹ X) *
    uncayley (2 : F)⁻¹ (2 : F)⁻¹ X = 1 at hh
  rw [orthogonal_iff_gram, uncayleyUnit_val]
  have hleft := form_mul_inverse (reversal lengths) (coefficient lengths a)
    (reversal_involutive lengths) (coefficient_nonzero lengths a ha)
  simp only [formAdjoint, adjoint, AlgEquiv.coe_refl, Matrix.map_id] at hh
  calc
    _ = gram lengths a * (inverseFormMatrix (reversal lengths) (coefficient lengths a) *
        (uncayley (2 : F)⁻¹ (2 : F)⁻¹ X).transpose * gram lengths a *
          uncayley (2 : F)⁻¹ (2 : F)⁻¹ X) := by
            simp only [gram, ← mul_assoc, hleft, one_mul]
    _ = _ := by simp only [gram, hh, mul_one]

theorem traceHom_surjective (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) :
    Function.Surjective (traceHom lengths a ha hodd) := by
  intro t
  obtain ⟨X, hX, hskew, ht⟩ := exists_skew_trace lengths a ha hodd htwo s hs t.toAdd
  have hfil := grade_le_filtration (weights lengths) 2 2 le_rfl hX
  have hnil := isNilpotent_of_positive_filtration (weights lengths) 2 (by decide) X hfil
  let u := uncayleyUnit (2 : F)⁻¹ (2 : F)⁻¹ X hnil
  have hu : u ∈ positiveOrthogonal lengths a ha hodd := by
    refine ⟨uncayley_mem_orthogonal lengths a ha hodd X hnil hskew, ?_⟩
    change u.val - 1 ∈ filtration F (weights lengths) 1
    rw [show u.val = uncayley (2 : F)⁻¹ (2 : F)⁻¹ X from uncayleyUnit_val _ _ _ hnil]
    exact filtration_antitone (weights lengths) (by decide : (1 : ℤ) ≤ 2)
      (uncayley_sub_one_mem_filtration _ _ (half_sum htwo) _ 2 (by decide) X hfil)
  refine ⟨⟨u, hu⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [traceHom_apply]
  change traceAgainst (shiftOperator lengths F) (u.val - 1) = t.toAdd
  rw [show u.val = uncayley (2 : F)⁻¹ (2 : F)⁻¹ X from uncayleyUnit_val _ _ _ hnil]
  exact (traceAgainst_eq_of_sub_mem (weights lengths) (-2) 4 (by decide)
    (shiftOperator lengths F) _ X (shiftOperator_mem_grade lengths F)
    (uncayley_sub_one_sub_mem_filtration _ _ (half_sum htwo) _ 2 (by decide) X hfil)).trans ht

variable (p : ℕ) [Fact p.Prime] [Finite F] [Algebra (ZMod p) F]

def theta (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    positiveOrthogonal lengths a ha hodd →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp (traceHom lengths a ha hodd)

theorem theta_apply (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (u : positiveOrthogonal lengths a ha hodd) :
    (theta lengths a p ha hodd u : ℂ) = FiniteAdditiveCharacterFieldR2.primeCharacter p
      (Algebra.trace (ZMod p) F (Matrix.trace
        (shiftOperator lengths F * cayley (2 : F)⁻¹ (2 : F)⁻¹ u.val.val))) := by
  change (FiniteAdditiveCharacterFieldR2.linearCharacter p
    (Algebra.trace (ZMod p) F) (traceHom lengths a ha hodd u) : ℂ) = _
  rw [FiniteAdditiveCharacterFieldR2.linearCharacter_apply, traceHom_cayley lengths a ha hodd htwo u,
    FiniteAdditiveCharacterFieldR2.character_apply]

theorem theta_order (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) :
    orderOf (theta lengths a p ha hodd) = p := by
  unfold theta
  rw [ComplementQuotientLines.orderOf_comp_of_surjective _
    (traceHom_surjective lengths a ha hodd htwo s hs),
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter_order]

theorem theta_field (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) :
    characterField (fun u => (theta lengths a p ha hodd u : ℂ)) = cyclotomicField p := by
  change characterField ((fun c : Multiplicative F =>
    (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F c : ℂ)) ∘ traceHom lengths a ha hodd) = _
  rw [characterField_comp_eq_of_surjective _ _ (traceHom_surjective lengths a ha hodd htwo s hs),
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter_field]

end Feit.OddDOriginalOrthogonalTraceR58
