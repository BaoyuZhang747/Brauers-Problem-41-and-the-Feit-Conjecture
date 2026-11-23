import Feit.OddDOriginalRepeatedPairTensorR67
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Actual selected tensor-column action for the repeated odd-D pair.

The frame lives only in the literal selected tensor summand. Its positive and
negative columns are the original string/dual-string vectors tensored with
the two columns of C. No global basis of the orthogonal complement is chosen.
The later Spin chart application supplies its uniform eigenvector and fixed
complement laws; the equality with the SAME onePlanePairHom is derived here.
The actual Gram/Clifford half-polar interpretation remains explicit there.
-/
noncomputable section
set_option Elab.async false
open scoped BigOperators Kronecker Matrix
namespace Feit.OddDOriginalRepeatedPlaneActionR67
open OddDOriginalRepeatedTaylorProjectorR67 OddDOriginalRepeatedComponentModelR67
open OddDOriginalRepeatedNaturalAttachmentR67 OddDOriginalRepeatedPairTensorR67

section Block
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {n : I → Type*} [∀ i, Fintype (n i)]

theorem block_diagonal_mulVec (M : ∀ i, Matrix (n i) (n i) K)
    (v : (Σ i, n i) → K) (i : I) (a : n i) :
    (Matrix.blockDiagonal' M *ᵥ v) ⟨i,a⟩ =
      (M i *ᵥ fun b => v ⟨i,b⟩) a := by
  classical
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ,
    Finset.sum_sigma, Matrix.blockDiagonal'_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    apply Finset.sum_eq_zero
    intro b hb
    rw [dif_neg hj.symm, zero_mul]
end Block

section TensorColumn
variable {K n m : Type*} [Field K] [Fintype n] [Fintype m] [DecidableEq n]

theorem one_kronecker_mul_column (A : Matrix m m K) (v : n → K) (w : m → K)
    (j : n) (b : m) :
    (((1 : Matrix n n K) ⊗ₖ A) *ᵥ (fun p : n × m => v p.1 * w p.2)) (j,b) =
      v j * (A *ᵥ w) b := by
  classical
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ,
    Finset.sum_product, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single j]
  · simp only [ite_true, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  · intro j' hj'
    apply Finset.sum_eq_zero
    intro k hk
    simp [hj'.symm]
end TensorColumn

section Original
variable {s t : ℕ} {K : Type*} [Field K]
variable (lengths : SignIndex s t → ℕ)
variable (J X : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
variable (B : ∀ i : SignIndex s t, Matrix (Fin (multiplicity i)) (Fin (multiplicity i)) K)
variable (reduce : orthogonalCentralizer J X →* (∀ i, Factor B i))
variable (embed : (∀ i, Factor B i) →* orthogonalCentralizer J X)
variable (L : PublishedNaturalTensorInput lengths J X B reduce embed)
variable (a : Fin (t-s)) (C : (Matrix (Fin 2) (Fin 2) K)ˣ)
variable (hC : Mul.mul (α := Matrix (Fin 2) (Fin 2) K) C.val.transpose
  (B (Sum.inr a)) * C.val = hyperbolicPlane)

def blockInclude (v : Fin (lengths (Sum.inr a)) × Fin 2 → K) :
    TensorIndex lengths → K :=
  fun x => (Function.update (fun i => (0 : Fin (lengths i) × Fin (multiplicity i) → K))
    (Sum.inr a) v) x.1 x.2

def blockIncludeLinear :
    (Fin (lengths (Sum.inr a)) × Fin 2 → K) →ₗ[K] (TensorIndex lengths → K) where
  toFun := blockInclude lengths a
  map_add' v w := by
    funext x
    rcases x with ⟨i,p⟩
    by_cases hi : i = Sum.inr a
    · subst i
      simp [blockInclude, Function.update] <;> rfl
    · simp [blockInclude, Function.update, hi]
  map_smul' r v := by
    funext x
    rcases x with ⟨i,p⟩
    by_cases hi : i = Sum.inr a
    · subst i
      simp [blockInclude, Function.update] <;> rfl
    · simp [blockInclude, Function.update, hi]

theorem blockInclude_selected (v : Fin (lengths (Sum.inr a)) × Fin 2 → K)
    (j : Fin (lengths (Sum.inr a))) (k : Fin 2) :
    blockInclude lengths a v ⟨Sum.inr a,(j,k)⟩ = v (j,k) := by
  simp [blockInclude, Function.update] <;> rfl

theorem blockInclude_other (v : Fin (lengths (Sum.inr a)) × Fin 2 → K)
    (i : SignIndex s t) (hi : i ≠ Sum.inr a)
    (p : Fin (lengths i) × Fin (multiplicity i)) :
    blockInclude lengths a v ⟨i,p⟩ = 0 := by
  simp [blockInclude, Function.update, hi]

def tensorColumn (v : Fin (lengths (Sum.inr a)) → K) (k : Fin 2) :
    TensorIndex lengths → K :=
  blockInclude lengths a (fun p => v p.1 * C.val p.2 k)

def planeWeight (z : Kˣ) (k : Fin 2) : K := ![(z : K),((z⁻¹ : Kˣ) : K)] k

include L in
theorem original_plane_column_action (z : Kˣ)
    (v : Fin (lengths (Sum.inr a)) → K) (k : Fin 2) :
    (onePlanePairHom lengths J X B reduce embed L a C hC z).val.val.val *ᵥ
        tensorColumn lengths a C v k =
      planeWeight z k • tensorColumn lengths a C v k := by
  classical
  rw [original_one_plane_pair_matrix]
  funext x
  rcases x with ⟨i,p⟩
  rw [block_diagonal_mulVec]
  by_cases hi : i = Sum.inr a
  · subst i
    rcases p with ⟨j,b⟩
    have hcol :
        (C.val * planeDiagonal z * (C⁻¹).val) * C.val = C.val * planeDiagonal z := by
      simp [Matrix.mul_assoc]
    have hentry : ((C.val * planeDiagonal z * (C⁻¹).val) * C.val) b k =
        C.val b k * planeWeight z k :=
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M b k) hcol).trans
        (Matrix.mul_diagonal (planeWeight z) C.val b k)
    have hv : (fun q => tensorColumn lengths a C v k ⟨Sum.inr a,q⟩) =
        (fun q : Fin (lengths (Sum.inr a)) × Fin 2 => v q.1 * C.val q.2 k) := by
      funext q
      exact blockInclude_selected lengths a _ q.1 q.2
    rw [hv, original_one_plane_selected_matrix]
    have hmul := one_kronecker_mul_column
      (C.val * planeDiagonal z * (C⁻¹).val) v (fun q : Fin 2 => C.val q k) j b
    refine hmul.trans ?_
    change v j * (((C.val * planeDiagonal z * (C⁻¹).val) * C.val) b k) =
      planeWeight z k * tensorColumn lengths a C v k ⟨Sum.inr a,(j,b)⟩
    calc
      _ = v j * (C.val b k * planeWeight z k) :=
        congrArg (fun x : K => v j * x) hentry
      _ = planeWeight z k * (v j * C.val b k) := by ring
      _ = _ := congrArg (fun x : K => planeWeight z k * x) (congrFun hv (j,b)).symm
  · simp [Matrix.mulVec, dotProduct, tensorColumn, blockInclude, Function.update, hi]

include L in
theorem original_plane_outside_action (z : Kˣ) (v : TensorIndex lengths → K)
    (hv : ∀ p : Fin (lengths (Sum.inr a)) × Fin 2, v ⟨Sum.inr a,p⟩ = 0) :
    (onePlanePairHom lengths J X B reduce embed L a C hC z).val.val.val *ᵥ v = v := by
  classical
  rw [original_one_plane_pair_matrix]
  funext x
  rcases x with ⟨i,p⟩
  rw [block_diagonal_mulVec]
  by_cases hi : i = Sum.inr a
  · subst i
    simp only [Matrix.mulVec, dotProduct]
    trans 0
    · apply Finset.sum_eq_zero
      intro q hq
      rw [hv q, mul_zero]
    · exact (hv p).symm
  · simp [onePlaneFactors, Function.update, hi, Matrix.one_kronecker_one,
      Matrix.one_mulVec]

/-- Actual selected-block basis data; no operator/projection outcome is a field. -/
structure SelectedTensorFrame where
  basis : Module.Basis (Fin (lengths (Sum.inr a)) ⊕ Fin (lengths (Sum.inr a))) K
    (Fin (lengths (Sum.inr a)) × Fin 2 → K)
  positive : Fin (lengths (Sum.inr a)) → Fin (lengths (Sum.inr a)) → K
  negative : Fin (lengths (Sum.inr a)) → Fin (lengths (Sum.inr a)) → K
  basis_positive : ∀ j, basis (Sum.inl j) = fun p => positive j p.1 * C.val p.2 0
  basis_negative : ∀ j, basis (Sum.inr j) = fun p => negative j p.1 * C.val p.2 1

variable (frame : SelectedTensorFrame lengths a C)

include L in
/-- A uniform chart's column/fixed-complement laws determine the literal
original matrix. The later original Spin caller must supply those laws from
the SAME actual quadratic-space chart, not assume this resulting equality. -/
theorem original_plane_matrix_from_columns (z : Kˣ)
    (M : Matrix (TensorIndex lengths) (TensorIndex lengths) K)
    (hplus : ∀ j, M *ᵥ tensorColumn lengths a C (frame.positive j) 0 =
      (z : K) • tensorColumn lengths a C (frame.positive j) 0)
    (hminus : ∀ j, M *ᵥ tensorColumn lengths a C (frame.negative j) 1 =
      ((z⁻¹ : Kˣ) : K) • tensorColumn lengths a C (frame.negative j) 1)
    (houtside : ∀ v : TensorIndex lengths → K,
      (∀ p : Fin (lengths (Sum.inr a)) × Fin 2, v ⟨Sum.inr a,p⟩ = 0) → M *ᵥ v = v) :
    M = (onePlanePairHom lengths J X B reduce embed L a C hC z).val.val.val := by
  classical
  let N := (onePlanePairHom lengths J X B reduce embed L a C hC z).val.val.val
  have hblock : M.mulVecLin.comp (blockIncludeLinear lengths a) =
      N.mulVecLin.comp (blockIncludeLinear lengths a) := by
    apply frame.basis.ext
    intro j
    cases j with
    | inl j =>
      change M *ᵥ blockInclude lengths a (frame.basis (Sum.inl j)) =
        N *ᵥ blockInclude lengths a (frame.basis (Sum.inl j))
      rw [frame.basis_positive]
      change M *ᵥ tensorColumn lengths a C (frame.positive j) 0 =
        N *ᵥ tensorColumn lengths a C (frame.positive j) 0
      rw [hplus]
      simpa [N, planeWeight] using
        (original_plane_column_action lengths J X B reduce embed L a C hC z (frame.positive j) 0).symm
    | inr j =>
      change M *ᵥ blockInclude lengths a (frame.basis (Sum.inr j)) =
        N *ᵥ blockInclude lengths a (frame.basis (Sum.inr j))
      rw [frame.basis_negative]
      change M *ᵥ tensorColumn lengths a C (frame.negative j) 1 =
        N *ᵥ tensorColumn lengths a C (frame.negative j) 1
      rw [hminus]
      simpa [N, planeWeight] using
        (original_plane_column_action lengths J X B reduce embed L a C hC z (frame.negative j) 1).symm
  apply Matrix.mulVec_injective
  funext v
  let v0 := blockInclude lengths a (fun p => v ⟨Sum.inr a,p⟩)
  have hv : ∀ p : Fin (lengths (Sum.inr a)) × Fin 2, (v-v0) ⟨Sum.inr a,p⟩ = 0 := by
    intro p
    rcases p with ⟨j,k⟩
    exact sub_eq_zero.mpr
      (blockInclude_selected lengths a (fun p => v ⟨Sum.inr a,p⟩) j k).symm
  have h0 : M *ᵥ v0 = N *ᵥ v0 :=
    DFunLike.congr_fun hblock (fun p => v ⟨Sum.inr a,p⟩)
  have h1 : M *ᵥ (v-v0) = N *ᵥ (v-v0) := by
    rw [houtside _ hv]
    exact (original_plane_outside_action lengths J X B reduce embed L a C hC z _ hv).symm
  have hh := congrArg₂ (· + ·) h0 h1
  have hvsplit : v0 + (v-v0) = v := by abel
  simpa only [← Matrix.mulVec_add, hvsplit] using hh
end Original
end Feit.OddDOriginalRepeatedPlaneActionR67
