import Feit.CenteredJordanStringsR2

/-! The actual finite direct sum of centered Jordan strings. Blockwise
intertwining and the proved single-string calculation force the degree-one
centralizer to be zero, hence the actual commutator map is injective. -/

noncomputable section
namespace Feit.CenteredJordanSumR2

open JordanStringMatricesR2 MatrixWeightTracePairingR2

variable {S : Type*} (lengths : S → ℕ)

/-- The literal basis index of a sum of centered strings. -/
abbrev Index := Σ s : S, Fin (lengths s)

def weights (i : Index lengths) : ℤ := CenteredJordanStringsR2.weight (lengths i.1) i.2

variable (K : Type*) [Field K] [Fintype S] [DecidableEq S]

/-- The actual block-diagonal lowering operator. -/
def shiftOperator : Matrix (Index lengths) (Index lengths) K :=
  Matrix.blockDiagonal' fun s => shift K (lengths s)

variable {K lengths}

def block (x : Matrix (Index lengths) (Index lengths) K) (s t : S) :
    Matrix (Fin (lengths s)) (Fin (lengths t)) K :=
  x.submatrix (fun i : Fin (lengths s) => ⟨s, i⟩)
    (fun j : Fin (lengths t) => ⟨t, j⟩)

theorem block_shift_mul (x : Matrix (Index lengths) (Index lengths) K) (s t : S) :
    block (shiftOperator lengths K * x) s t = shift K (lengths s) * block x s t := by
  ext i j
  simp [block, shiftOperator, Matrix.mul_apply, Fintype.sum_sigma,
    Matrix.blockDiagonal'_apply]

theorem block_mul_shift (x : Matrix (Index lengths) (Index lengths) K) (s t : S) :
    block (x * shiftOperator lengths K) s t = block x s t * shift K (lengths t) := by
  ext i j
  simp [block, shiftOperator, Matrix.mul_apply, Fintype.sum_sigma,
    Matrix.blockDiagonal'_apply]

omit [Fintype S] [DecidableEq S] in
theorem block_mem_grade (a : ℤ) (x : Matrix (Index lengths) (Index lengths) K)
    (hx : x ∈ grade K (weights lengths) a) (s t : S) :
    block x s t ∈ CenteredJordanStringsR2.rectangularGrade K (lengths s) (lengths t) a := by
  intro i j hij
  exact hx ⟨s, i⟩ ⟨t, j⟩ hij

variable (lengths K)

omit [Fintype S] in
theorem shiftOperator_mem_grade : shiftOperator lengths K ∈ grade K (weights lengths) (-2) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ hij
  by_cases hst : s = t
  · subst t
    exact (Matrix.blockDiagonal'_apply_eq (fun r : S => shift K (lengths r)) s i j).trans
      (CenteredJordanStringsR2.shift_mem_grade K (lengths s) i j hij)
  · exact Matrix.blockDiagonal'_apply_ne (fun r : S => shift K (lengths r)) i j hst

/-- No positive-degree matrix commutes with this actual direct sum of strings. -/
theorem positive_degree_centralizer_eq_zero (a : ℤ) (ha : 0 < a)
    (x : Matrix (Index lengths) (Index lengths) K)
    (hcomm : shiftOperator lengths K * x = x * shiftOperator lengths K)
    (hgrade : x ∈ grade K (weights lengths) a) : x = 0 := by
  ext ⟨s, i⟩ ⟨t, j⟩
  have hblock := congrArg (fun z => block z s t) hcomm
  rw [block_shift_mul, block_mul_shift] at hblock
  have hz := CenteredJordanStringsR2.positive_degree_intertwiner_eq_zero a ha
    (block x s t) hblock (block_mem_grade a x hgrade s t)
  exact congrArg (fun z => z i j) hz

theorem degree_one_centralizer_eq_zero
    (x : Matrix (Index lengths) (Index lengths) K)
    (hcomm : shiftOperator lengths K * x = x * shiftOperator lengths K)
    (hgrade : x ∈ grade K (weights lengths) 1) : x = 0 :=
  positive_degree_centralizer_eq_zero lengths K 1 (by decide) x hcomm hgrade

/-- The actual commutator lowers degree one to degree minus one. -/
def adShift : grade K (weights lengths) 1 →ₗ[K] grade K (weights lengths) (-1) where
  toFun x := ⟨shiftOperator lengths K * x.val - x.val * shiftOperator lengths K, by
    apply Submodule.sub_mem
    · simpa using mul_mem_grade (weights lengths) (-2) 1 _ _
        (shiftOperator_mem_grade lengths K) x.property
    · simpa using mul_mem_grade (weights lengths) 1 (-2) _ _
        x.property (shiftOperator_mem_grade lengths K)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, mul_add, add_mul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    simp [smul_sub]

@[simp] theorem adShift_apply (x : grade K (weights lengths) 1) :
    (adShift lengths K x).val =
      shiftOperator lengths K * x.val - x.val * shiftOperator lengths K := rfl

theorem adShift_eq_zero_iff (x : grade K (weights lengths) 1) :
    adShift lengths K x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    apply degree_one_centralizer_eq_zero lengths K x.val _ x.property
    exact sub_eq_zero.mp (congrArg Subtype.val h)
  · rintro rfl
    exact map_zero _

/-- Injectivity is derived from the literal block equations and string weights. -/
theorem adShift_injective : Function.Injective (adShift lengths K) := by
  intro x y h
  have hzero : adShift lengths K (x - y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp ((adShift_eq_zero_iff lengths K (x - y)).mp hzero)

end Feit.CenteredJordanSumR2
