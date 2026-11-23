import Feit.CenteredUnitaryCayleyJordanR3
import Feit.WeightedUnipotentPGroupR2

/-! The literal symmetric form on the manuscript's odd Jordan chains.
The coefficient involution is the identity. Arbitrary nonzero coefficients
retain the rational diagonal multiplicity form; no quadratic-unitary or GL
matrix is substituted for an orthogonal point. The same positive shift gives
an actual nonidentity orthogonal Cayley point and an actual p-subgroup.

The original rational basis, Spin cover, radical identification, trace-dual
theta and finite-centre interpretation remain separate application data. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalOrthogonalOddChainsR58
open CenteredJordanSumR2 CenteredStringHermitianR2
open WeightedReversalHermitianR2 WeightedMatrixFiltrationR2
open WeightedUnipotentSubgroupsR2 AllCharacteristicCayleyR2

variable {S F : Type*} [Fintype S] [DecidableEq S] [Field F]
  (lengths : S → ℕ) (a : S → F)

abbrev ChainMatrix := Matrix (Index lengths) (Index lengths) F

/-- The actual diagonal multiplicity coefficient and alternating chain sign. -/
def coefficient (i : Index lengths) : F := a i.1 * (-1 : F) ^ i.2.val

private theorem coefficient_ne_zero (ha : ∀ s, a s ≠ 0) (i : Index lengths) :
    coefficient lengths a i ≠ 0 :=
  mul_ne_zero (ha i.1) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem coefficient_next (s : S) (i j : Fin (lengths s))
    (hij : j.val = i.val + 1) :
    coefficient lengths a ⟨s, j⟩ = -coefficient lengths a ⟨s, i⟩ := by
  simp only [coefficient, hij, pow_succ]
  ring

private theorem coefficient_reversal (hodd : ∀ s, Odd (lengths s))
    (i : Index lengths) :
    coefficient lengths a (reversal lengths i) = coefficient lengths a i := by
  rcases i with ⟨s, i⟩
  have he : Even (lengths s - 1) := Nat.Odd.sub_odd (hodd s) (by decide : Odd 1)
  have hsum : i.rev.val + i.val = lengths s - 1 := by
    rw [Fin.val_rev]
    omega
  have hp : (-1 : F) ^ i.rev.val * (-1 : F) ^ i.val = 1 := by
    rw [← pow_add, hsum, he.neg_one_pow]
  have hs : (-1 : F) ^ i.val * (-1 : F) ^ i.val = 1 := by
    rw [← mul_pow]
    simp
  change a s * (-1 : F) ^ i.rev.val = a s * (-1 : F) ^ i.val
  apply mul_right_cancel₀ (pow_ne_zero i.val (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)))
  simp only [mul_assoc, hp, hs]

/-- The manuscript's actual symmetric anti-diagonal Gram matrix. -/
def gram : ChainMatrix (F := F) lengths :=
  formMatrix (reversal lengths) (coefficient lengths a)

theorem gram_symmetric (hodd : ∀ s, Odd (lengths s)) :
    (gram lengths a).transpose = gram lengths a := by
  have h := form_hermitian (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
    (coefficient lengths a) (reversal_involutive lengths)
    (fun i => (coefficient_reversal lengths a hodd i).symm)
  simpa only [AlgEquiv.coe_refl, Matrix.map_id, gram] using h

theorem gram_invertible (ha : ∀ s, a s ≠ 0) :
    IsUnit (gram lengths a) := by
  refine ⟨⟨gram lengths a, inverseFormMatrix (reversal lengths) (coefficient lengths a),
    ?_, ?_⟩, rfl⟩
  · exact form_mul_inverse _ _ (reversal_involutive lengths)
      (coefficient_ne_zero lengths a ha)
  · exact inverse_mul_form _ _ (reversal_involutive lengths)
      (coefficient_ne_zero lengths a ha)

/-- Ordinary bilinear adjoint: the coefficient action is literally identity. -/
def formAdjoint (x : ChainMatrix (F := F) lengths) : ChainMatrix (F := F) lengths :=
  adjoint (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths) (coefficient lengths a) x

@[instance_reducible] private def scalarStarRing : StarRing F where
  star := id
  star_involutive := fun _ => rfl
  star_mul x y := mul_comm x y
  star_add _ _ := rfl

@[instance_reducible] private def formStarRing (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    StarRing (ChainMatrix (F := F) lengths) where
  star := formAdjoint lengths a
  star_involutive := adjoint_involutive _ _ _ (reversal_involutive lengths)
    (coefficient_ne_zero lengths a ha) (fun _ => rfl)
    (fun i => (coefficient_reversal lengths a hodd i).symm)
  star_mul := adjoint_mul _ _ _ (reversal_involutive lengths)
    (coefficient_ne_zero lengths a ha)
  star_add := adjoint_add _ _ _

/-- The actual Gram-preserving subgroup of invertible matrices. -/
def orthogonal (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    Subgroup (ChainMatrix (F := F) lengths)ˣ := by
  letI := formStarRing lengths a ha hodd
  exact (Unitary.toUnits : unitary (ChainMatrix (F := F) lengths) →*
    (ChainMatrix (F := F) lengths)ˣ).range

private theorem mem_orthogonal (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (u : (ChainMatrix (F := F) lengths)ˣ) :
    u ∈ orthogonal lengths a ha hodd ↔
      formAdjoint lengths a u.val * u.val = 1 ∧
        u.val * formAdjoint lengths a u.val = 1 := by
  letI := formStarRing lengths a ha hodd
  change (∃ x : unitary (ChainMatrix (F := F) lengths), Unitary.toUnits x = u) ↔
    u.val ∈ unitary (ChainMatrix (F := F) lengths)
  constructor
  · rintro ⟨x, rfl⟩
    exact x.property
  · intro h
    exact ⟨⟨u.val, h⟩, Units.ext rfl⟩

theorem orthogonal_iff_gram (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (u : (ChainMatrix (F := F) lengths)ˣ) :
    u ∈ orthogonal lengths a ha hodd ↔
      u.val.transpose * gram lengths a * u.val = gram lengths a := by
  letI := formStarRing lengths a ha hodd
  rw [mem_orthogonal]
  change u.val ∈ unitary (ChainMatrix (F := F) lengths) ↔ _
  rw [u.isUnit.mem_unitary_iff_star_mul_self]
  change formAdjoint lengths a u.val * u.val = 1 ↔ _
  have hleft := form_mul_inverse (reversal lengths) (coefficient lengths a)
    (reversal_involutive lengths) (coefficient_ne_zero lengths a ha)
  have hright := inverse_mul_form (reversal lengths) (coefficient lengths a)
    (reversal_involutive lengths) (coefficient_ne_zero lengths a ha)
  simp only [formAdjoint, adjoint, AlgEquiv.coe_refl, Matrix.map_id]
  constructor
  · intro h
    calc
      _ = gram lengths a * (inverseFormMatrix (reversal lengths) (coefficient lengths a) *
          u.val.transpose * gram lengths a * u.val) := by
            simp only [gram, ← mul_assoc, hleft, one_mul]
      _ = _ := by simp only [gram, h, mul_one]
  · intro h
    calc
      _ = inverseFormMatrix (reversal lengths) (coefficient lengths a) *
          (u.val.transpose * gram lengths a * u.val) := by
            simp only [gram, mul_assoc]
      _ = 1 := by rw [h]; exact hright

/-- Orthogonal positive-weight points for the SAME centered-chain grading. -/
def positiveOrthogonal (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    Subgroup (ChainMatrix (F := F) lengths)ˣ :=
  orthogonal lengths a ha hodd ⊓ unitSubgroup F (weights lengths) 1 (by decide)

private theorem transpose_shift_skew (ha : ∀ s, a s ≠ 0) :
    formAdjoint lengths a (shiftOperator lengths F).transpose =
      -(shiftOperator lengths F).transpose := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [formAdjoint, adjoint_apply _ _ _ (reversal_involutive lengths)]
  by_cases hst : s = t
  · subst t
    simp only [reversal_apply, Matrix.transpose_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_eq, Matrix.neg_apply, AlgEquiv.coe_refl, id_eq]
    by_cases hij : j.val = i.val + 1
    · have hrev : i.rev.val = j.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_pos hrev, if_pos hij, mul_one]
      rw [coefficient_next lengths a s j.rev i.rev hrev]
      simp only [inv_neg, neg_mul]
      rw [inv_mul_cancel₀ (coefficient_ne_zero lengths a ha ⟨s, j.rev⟩)]
    · have hrev : i.rev.val ≠ j.rev.val + 1 := by simp only [Fin.val_rev]; omega
      simp only [JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
        if_neg hrev, if_neg hij, mul_zero, zero_mul, neg_zero]
  · simp only [reversal_apply, Matrix.transpose_apply, shiftOperator,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift F (lengths s))
        i.rev j.rev hst,
      Matrix.blockDiagonal'_apply_ne (fun s : S => JordanStringMatricesR2.shift F (lengths s))
        j i (Ne.symm hst), Matrix.neg_apply, AlgEquiv.coe_refl, id_eq,
      mul_zero, zero_mul, neg_zero]

theorem positive_shift_skew (ha : ∀ s, a s ≠ 0) :
    formAdjoint lengths a (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths) =
      -CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths := by
  rw [CenteredUnitaryCayleyJordanR3.positiveElement]
  unfold formAdjoint adjoint
  rw [Matrix.map_neg _ (map_neg _), Matrix.transpose_neg, mul_neg, neg_mul]
  change -(formAdjoint lengths a (shiftOperator lengths F).transpose) = _
  rw [transpose_shift_skew lengths a ha]

private theorem half_add_half (htwo : (2 : F) ≠ 0) : (2 : F)⁻¹ + (2 : F)⁻¹ = 1 := by
  rw [← two_mul, mul_inv_cancel₀ htwo]

private theorem uncayley_orthogonal (ha : ∀ s, a s ≠ 0)
    (hodd : ∀ s, Odd (lengths s)) :
    uncayleyUnit (2 : F)⁻¹ (2 : F)⁻¹
        (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths)
        (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths) ∈
      orthogonal lengths a ha hodd := by
  letI := scalarStarRing (F := F)
  letI := formStarRing lengths a ha hodd
  letI : Star (ChainMatrix (F := F) lengths) := ⟨formAdjoint lengths a⟩
  letI : StarModule F (ChainMatrix (F := F) lengths) :=
    ⟨adjoint_smul (AlgEquiv.refl : F ≃ₐ[F] F) (reversal lengths)
      (coefficient lengths a) (reversal_involutive lengths)⟩
  rw [mem_orthogonal, uncayleyUnit_val]
  exact StarCayleyR2.uncayley_mem_unitary (2 : F)⁻¹ _
    (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths)
    (positive_shift_skew lengths a ha)

/-- The actual orthogonal Cayley element, not an arbitrary weighted matrix. -/
def cayleyPoint (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) : positiveOrthogonal lengths a ha hodd := by
  refine ⟨uncayleyUnit (2 : F)⁻¹ (2 : F)⁻¹
    (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths)
    (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths),
    uncayley_orthogonal lengths a ha hodd, ?_⟩
  change (uncayleyUnit (2 : F)⁻¹ (2 : F)⁻¹
    (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths)
    (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths)).val - 1 ∈
      filtration F (weights lengths) 1
  rw [uncayleyUnit_val]
  apply uncayley_sub_one_mem_filtration _ _ (half_add_half htwo) _ 1 (by decide)
  exact filtration_antitone (weights lengths) (by decide : (1 : ℤ) ≤ 2)
    (CenteredUnitaryCayleyJordanR3.positiveElement_filtered lengths)

theorem cayleyPoint_val (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) :
    (cayleyPoint lengths a ha hodd htwo).val.val =
      uncayley (2 : F)⁻¹ (2 : F)⁻¹
        (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths) :=
  uncayleyUnit_val _ _ _ (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths)

theorem cayleyPoint_ne_one (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s))
    (htwo : (2 : F) ≠ 0) (s : S) (hs : 2 ≤ lengths s) :
    cayleyPoint lengths a ha hodd htwo ≠ 1 := by
  intro h
  have he := congrArg (fun u : positiveOrthogonal lengths a ha hodd => u.val.val) h
  rw [cayleyPoint_val] at he
  have hc := cayley_uncayley (2 : F)⁻¹ (2 : F)⁻¹ (half_add_half htwo)
    (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths)
    (CenteredUnitaryCayleyJordanR3.positiveElement_nilpotent (K := F) lengths)
  change uncayley (2 : F)⁻¹ (2 : F)⁻¹
    (CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths) = 1 at he
  rw [he] at hc
  have hz : CenteredUnitaryCayleyJordanR3.positiveElement (K := F) lengths = 0 := by
    simpa only [cayley, sub_self, zero_mul] using hc.symm
  have hentry := congrArg (fun x : ChainMatrix (F := F) lengths =>
    x ⟨s, ⟨0, by omega⟩⟩ ⟨s, ⟨1, by omega⟩⟩) hz
  have hzero : (-1 : F) = 0 := by
    simpa only [CenteredUnitaryCayleyJordanR3.positiveElement, Matrix.neg_apply,
      Matrix.transpose_apply, shiftOperator, Matrix.blockDiagonal'_apply_eq,
      JordanStringMatricesR2.shift, JordanStringMatricesR2.translation,
      if_pos (by rfl : (1 : ℕ) = 0 + 1), ite_true, Matrix.zero_apply] using hentry
  exact (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)) hzero

theorem positiveOrthogonal_isPGroup [Finite F] (p : ℕ) [CharP F p]
    (ha : ∀ s, a s ≠ 0) (hodd : ∀ s, Odd (lengths s)) :
    IsPGroup p (positiveOrthogonal lengths a ha hodd) :=
  (isPGroup_unitSubgroup F p (weights lengths) 1 (by decide)).to_inf_right

end Feit.OddDOriginalOrthogonalOddChainsR58
