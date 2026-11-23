import Feit.OddDOriginalRepeatedComponentModelR67
import Feit.WeightedUnipotentSpecialLinearR2
import Feit.DependentBlockDiagonalDetR6

/-! The natural-matrix join for the SAME repeated-part centralizer.

The public centralizer is literally the group of matrices preserving the
designated Gram matrix and commuting with the designated X. The source
contract is the embedded LS tensor section, its retraction and nilpotence of
the actual reduction kernel. No factorization, determinant-one subgroup,
reduced scalar sign, component map, cardinality or Taylor total is supplied.

The matrix basis must be the actual tensor basis for the original X and Gram
form. The prospective LS source has no inhabitant here. Actual Cayley,
partition/basis, identity-component, Spin/PSO/regular-group and Frobenius
bindings remain separate. In particular this proves a natural-matrix join,
not the final geometric component comparison or repeated-pair orbit result.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators Kronecker
namespace Feit.OddDOriginalRepeatedNaturalAttachmentR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67

section MatrixCentralizer
variable {K N : Type*} [Field K] [Fintype N] [DecidableEq N]

/-- The literal Gram-preserving, X-commuting natural matrix group. -/
def orthogonalCentralizer (J X : Matrix N N K) : Subgroup (Matrix N N K)ˣ where
  carrier := {g | g.val.transpose * J * g.val = J ∧ g.val * X = X * g.val}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    constructor
    · change (g.val * h.val).transpose * J * (g.val * h.val) = J
      calc
        _ = h.val.transpose * (g.val.transpose * J * g.val) * h.val := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = J := by rw [hg.1, hh.1]
    · change (g.val * h.val) * X = X * (g.val * h.val)
      calc
        _ = g.val * (h.val * X) := mul_assoc _ _ _
        _ = g.val * (X * h.val) := by rw [hh.2]
        _ = (g.val * X) * h.val := (mul_assoc _ _ _).symm
        _ = (X * g.val) * h.val := by rw [hg.2]
        _ = _ := mul_assoc _ _ _
  inv_mem' := by
    intro g hg
    constructor
    · calc
        (g⁻¹).val.transpose * J * (g⁻¹).val =
            (g⁻¹).val.transpose * (g.val.transpose * J * g.val) * (g⁻¹).val := by rw [hg.1]
        _ = (g.val * (g⁻¹).val).transpose * J * (g.val * (g⁻¹).val) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = J := by simp
    · calc
        (g⁻¹).val * X = (g⁻¹).val * (X * g.val) * (g⁻¹).val := by simp [mul_assoc]
        _ = (g⁻¹).val * (g.val * X) * (g⁻¹).val := by rw [hg.2]
        _ = X * (g⁻¹).val := by simp [← mul_assoc]

/-- The natural determinant of that same matrix; no sign representation. -/
def naturalDeterminant (J X : Matrix N N K) : orthogonalCentralizer J X →* K :=
  Matrix.detMonoidHom.comp ((Units.coeHom (Matrix N N K)).comp (orthogonalCentralizer J X).subtype)

/-- The actual determinant-one centralizer. -/
def naturalSO (J X : Matrix N N K) : Subgroup (orthogonalCentralizer J X) :=
  (naturalDeterminant J X).ker

/-- The actual scalar negative identity, as a point of the same centralizer. -/
def negativeIdentity (J X : Matrix N N K) : orthogonalCentralizer J X :=
  ⟨-1, by simp [orthogonalCentralizer]⟩

theorem negativeIdentity_matrix (J X : Matrix N N K) :
    (negativeIdentity J X).val.val = -1 := rfl

theorem negativeIdentity_central (J X : Matrix N N K) :
    negativeIdentity J X ∈ Subgroup.center (orthogonalCentralizer J X) := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Units.ext
  simp [negativeIdentity]

theorem negativeIdentity_square (J X : Matrix N N K) :
    negativeIdentity J X * negativeIdentity J X = 1 := by
  apply Subtype.ext
  apply Units.ext
  simp [negativeIdentity]

theorem negativeIdentity_in_SO (J X : Matrix N N K) (heven : Even (Fintype.card N)) :
    negativeIdentity J X ∈ naturalSO J X := by
  change Matrix.det (-1 : Matrix N N K) = 1
  rw [Matrix.det_neg, Matrix.det_one, mul_one, heven.neg_one_pow]
end MatrixCentralizer

section Tensor
variable {s t : ℕ} {K : Type*} [Field K]
variable (lengths : SignIndex s t → ℕ)

abbrev TensorIndex := Σ i : SignIndex s t, Fin (lengths i) × Fin (multiplicity i)

variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t,
  Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)

/-- The actual multiplicity isometries, with their literal natural matrices. -/
abbrev Factor (i : SignIndex s t) := orthogonalCentralizer (B i) 0

def factorMatrix (i : SignIndex s t) : Factor B i →*
    (Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)ˣ :=
  (orthogonalCentralizer (B i) 0).subtype

variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)

/-- Precise algebraic-point tensor-section clauses of the proposed LS input.
The same X/Gram centralizer is literal. Its original tensor-basis interpretation
and the connectedness of the geometric kernel are separate source obligations.
No determinant or scalar-reduction outcome is an input field. -/
structure PublishedNaturalTensorInput : Prop where
  section_eq : ∀ r, reduce (embed r) = r
  tensor_matrix : ∀ r, (embed r).val.val = Matrix.blockDiagonal' (fun i =>
    (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ (r i).val.val)
  radical_unipotent : ∀ q ∈ reduce.ker, IsNilpotent (q.val.val - 1)

variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)

include L in
theorem reduction_surjective : Function.Surjective reduce := by
  intro r
  exact ⟨embed r, L.section_eq r⟩

include L in
theorem natural_determinant_tensor (c : orthogonalCentralizer J X) :
    c.val.val.det = tensorProductDeterminant (fun i => ↥(Factor B i)) (factorMatrix B) lengths (reduce c) := by
  let e := embed (reduce c)
  let q := c * e⁻¹
  have hq : q ∈ reduce.ker := by
    change reduce (c * (embed (reduce c))⁻¹) = 1
    rw [map_mul, map_inv, L.section_eq, mul_inv_cancel]
  have hnil := L.radical_unipotent q hq
  have hdetq : q.val.val.det = 1 := by
    have hd := WeightedUnipotentSpecialLinearR2.det_one_add_of_isNilpotent
      (q.val.val - 1) hnil
    have he : 1 + (q.val.val - 1) = q.val.val := by abel
    rwa [he] at hd
  have hfactor : c = q * e := by simp [q]
  calc
    c.val.val.det = (q.val.val * e.val.val).det := by rw [hfactor]; rfl
    _ = e.val.val.det := by rw [Matrix.det_mul, hdetq, one_mul]
    _ = (Matrix.blockDiagonal' (fun i =>
        (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ
          (reduce c i).val.val)).det := by rw [show e = embed (reduce c) from rfl, L.tensor_matrix]
    _ = tensorProductDeterminant (fun i => ↥(Factor B i)) (factorMatrix B) lengths (reduce c) := by
      exact DependentBlockDiagonalDetR6.det_blockDiagonal
        (fun i : SignIndex s t => Fin (lengths i) × Fin (multiplicity i)) K _

variable (bits : ∀ i, Factor B i →* Multiplicative (ZMod 2))
variable (D : OrthogonalDeterminantDictionary (fun i => ↥(Factor B i)) (factorMatrix B) bits)

include L D in
theorem natural_determinant_sign (hodd : ∀ i, Odd (lengths i))
    (c : orthogonalCentralizer J X) :
    c.val.val.det = scalarSign (∑ i, Multiplicative.toAdd (bits i (reduce c i))) := by
  rw [natural_determinant_tensor lengths J X B reduce embed L c]
  exact tensor_product_determinant (fun i => ↥(Factor B i)) (factorMatrix B) bits D lengths hodd (reduce c)

include L D in
theorem natural_SO_eq_sign_special (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i)) :
    naturalSO J X = special (fun i => ↥(Factor B i)) bits reduce := by
  ext c
  change c.val.val.det = 1 ↔ c ∈ special (fun i => ↥(Factor B i)) bits reduce
  rw [natural_determinant_tensor lengths J X B reduce embed L c]
  exact (special_iff_determinant_one (fun i => ↥(Factor B i)) (factorMatrix B) bits reduce D
    h2 lengths hodd c).symm

def negativeFactors : ∀ i, Factor B i := fun i => negativeIdentity (B i) 0

include L in
theorem embedded_negativeFactors :
    embed (negativeFactors B) = negativeIdentity J X := by
  apply Subtype.ext
  apply Units.ext
  rw [L.tensor_matrix]
  change Matrix.blockDiagonal' (fun i =>
    (1 : Matrix (Fin (lengths i)) (Fin (lengths i)) K) ⊗ₖ
      (-1 : Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)) = -1
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    rcases a with ⟨a1, a2⟩
    rcases b with ⟨b1, b2⟩
    by_cases h1 : a1 = b1 <;> by_cases h2 : a2 = b2 <;>
      simp [Matrix.kroneckerMap_apply, Matrix.blockDiagonal'_apply_eq,
        Matrix.one_apply, h1, h2]
  · simp [Matrix.blockDiagonal'_apply_ne, hij]

include L in
theorem negativeIdentity_reduction :
    reduce (negativeIdentity J X) = negativeFactors B := by
  rw [← embedded_negativeFactors lengths J X B reduce embed L, L.section_eq]

include L in
theorem negativeIdentity_reduction_matrix (i : SignIndex s t) :
    (factorMatrix B i (reduce (negativeIdentity J X) i)).val = -1 := by
  rw [negativeIdentity_reduction lengths J X B reduce embed L]
  rfl

include L D in
theorem negativeIdentity_sign_vector (h2 : (2 : K) ≠ 0) :
    (fun i => Multiplicative.toAdd (bits i (reduce (negativeIdentity J X) i))) =
      (centralSign s t).val := by
  exact scalar_minus_identity_signs h2 _ _
    (fun i => D.determinant i (reduce (negativeIdentity J X) i))
    (negativeIdentity_reduction_matrix lengths J X B reduce embed L)

include L D in
/-- Both missing natural-matrix deductions at the SAME original X/Gram group.
The actual component/PSO/regular comparison is not part of this result. -/
theorem original_natural_determinant_and_scalar
    (h2 : (2 : K) ≠ 0) (hodd : ∀ i, Odd (lengths i)) :
    (∀ c : orthogonalCentralizer J X,
      c.val.val.det = scalarSign (∑ i, Multiplicative.toAdd (bits i (reduce c i)))) ∧
    naturalSO J X = special (fun i => ↥(Factor B i)) bits reduce ∧
    (∀ i, (factorMatrix B i (reduce (negativeIdentity J X) i)).val = -1) ∧
    (fun i => Multiplicative.toAdd (bits i (reduce (negativeIdentity J X) i))) =
      (centralSign s t).val := by
  exact ⟨natural_determinant_sign lengths J X B reduce embed L bits D hodd,
    natural_SO_eq_sign_special lengths J X B reduce embed L bits D h2 hodd,
    negativeIdentity_reduction_matrix lengths J X B reduce embed L,
    negativeIdentity_sign_vector lengths J X B reduce embed L bits D h2⟩
end Tensor
end Feit.OddDOriginalRepeatedNaturalAttachmentR67
