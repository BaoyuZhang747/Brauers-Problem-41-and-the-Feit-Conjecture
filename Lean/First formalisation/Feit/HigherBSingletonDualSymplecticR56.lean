import Feit.HigherBSingletonDualInvolutionR56
import Feit.HigherBSingletonSplitOrthogonalR55

/-! The actual split alternating-form matrix model for the unequal dual
involution. Its coordinates are exactly the two existing eigenspace blocks.
The standard paired form is reindexed, without changing its entries, and its
square is -1. The subgroup is the full stabilizer of that form inside GL.
The faithful inclusion, original parameter and central negative are constructed;
no matrix-identity, faithfulness or conjugacy outcome is assumed. Identification
with an original chosen symplectic basis/rational form, Jordan/series/central
twist applicability, and the Spin/character trace remain separate. -/
noncomputable section
set_option Elab.async false
open scoped MatrixGroups Classical
namespace Feit.HigherBSingletonDualSymplecticR56
open Matrix HigherBSingletonUnequalRestrictionR56

abbrev Index (u v : ℕ) := Σ s : Bool, Fin (if s then 2*v else 2*u)

private def pairIndex (r : ℕ) : (Fin r ⊕ Fin r) ≃ Fin (2*r) :=
  finSumFinEquiv.trans (finCongr (show r+r=2*r by omega))

/-- The standard paired alternating form on one even-dimensional block. -/
def pairedForm (K : Type) [Field K] (r : ℕ) : Matrix (Fin (2*r)) (Fin (2*r)) K :=
  Matrix.reindexRingEquiv K (pairIndex r)
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0)

private theorem pairedForm_square (K : Type) [Field K] (r : ℕ) :
    pairedForm K r * pairedForm K r = -1 := by
  unfold pairedForm
  rw [← map_mul]
  have he : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K) *
      Matrix.fromBlocks 0 (-1) 1 0 = -1 := by
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg, ← Matrix.fromBlocks_one]
  rw [he, map_neg, map_one]

private theorem pairedForm_transpose (K : Type) [Field K] (r : ℕ) :
    (pairedForm K r)ᵀ = -pairedForm K r := by
  change (Matrix.reindex (pairIndex r) (pairIndex r)
    (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0))ᵀ = _
  rw [Matrix.transpose_reindex]
  have he : (Matrix.fromBlocks (0 : Matrix (Fin r) (Fin r) K) (-1) 1 0 :
      Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) K)ᵀ =
      -Matrix.fromBlocks 0 (-1) 1 0 := by
    simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  rw [he]
  rfl

private def blockForm (K : Type) [Field K] (u v : ℕ) (s : Bool) :
    Matrix (Fin (if s then 2*v else 2*u)) (Fin (if s then 2*v else 2*u)) K :=
  match s with
  | false => pairedForm K u
  | true => pairedForm K v

private theorem blockForm_square (K : Type) [Field K] (u v : ℕ) (s : Bool) :
    blockForm K u v s * blockForm K u v s = -1 := by
  cases s <;> exact pairedForm_square K _

private theorem blockForm_transpose (K : Type) [Field K] (u v : ℕ) (s : Bool) :
    (blockForm K u v s)ᵀ = -blockForm K u v s := by
  cases s <;> exact pairedForm_transpose K _

/-- Orthogonal sum of the two standard alternating blocks. -/
def form (K : Type) [Field K] (u v : ℕ) : Matrix (Index u v) (Index u v) K :=
  Matrix.blockDiagonal' (blockForm K u v)

theorem form_square (K : Type) [Field K] (u v : ℕ) :
    form K u v * form K u v = -1 := by
  unfold form
  rw [← Matrix.blockDiagonal'_mul]
  simp only [blockForm_square]
  change Matrix.blockDiagonal' (-(fun s : Bool =>
    (1 : Matrix (Fin (if s then 2*v else 2*u))
      (Fin (if s then 2*v else 2*u)) K))) = -1
  rw [Matrix.blockDiagonal'_neg]
  congr 1
  exact Matrix.blockDiagonal'_one

theorem form_transpose (K : Type) [Field K] (u v : ℕ) :
    (form K u v)ᵀ = -form K u v := by
  unfold form
  rw [Matrix.blockDiagonal'_transpose]
  simp only [blockForm_transpose]
  exact Matrix.blockDiagonal'_neg _

/-- The full symplectic stabilizer of the specified split alternating form. -/
def symplectic (K : Type) [Field K] (u v : ℕ) : Subgroup (GL (Index u v) K) where
  carrier := {g | g.valᵀ * form K u v * g.val = form K u v}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    change (g.val*h.val)ᵀ * form K u v * (g.val*h.val) = form K u v
    calc
      _ = h.valᵀ * (g.valᵀ * form K u v * g.val) * h.val := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = form K u v := by rw [hg, hh]
  inv_mem' := by
    intro g hg
    change g.invᵀ * form K u v * g.inv = form K u v
    calc
      _ = g.invᵀ * (g.valᵀ * form K u v * g.val) * g.inv :=
        congrArg (fun A => g.invᵀ * A * g.inv) hg.symm
      _ = (g.val*g.inv)ᵀ * form K u v * (g.val*g.inv) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = form K u v := by rw [g.val_inv]; simp

def representation (K : Type) [Field K] (u v : ℕ) :
    symplectic K u v →* GL (Index u v) K := (symplectic K u v).subtype

theorem representation_injective (K : Type) [Field K] (u v : ℕ) :
    Function.Injective (representation K u v) := Subtype.val_injective

private def parameterGL (K : Type) [Field K] (u v : ℕ) : GL (Index u v) K where
  val := parameter K u v
  inv := parameter K u v
  val_inv := by simpa only [pow_two] using HigherBSingletonDualInvolutionR56.parameter_square K u v
  inv_val := by simpa only [pow_two] using HigherBSingletonDualInvolutionR56.parameter_square K u v

private theorem parameter_mem (K : Type) [Field K] (u v : ℕ) :
    parameterGL K u v ∈ symplectic K u v := by
  change (parameter K u v)ᵀ * form K u v * parameter K u v = form K u v
  unfold parameter form
  rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul,
    ← Matrix.blockDiagonal'_mul]
  congr 1
  funext s
  cases s <;> simp [blockForm]

/-- The same positive/negative unit eigenspace parameter as an actual symplectic element. -/
def originalParameter (K : Type) [Field K] (u v : ℕ) : symplectic K u v :=
  ⟨parameterGL K u v, parameter_mem K u v⟩

/-- The actual central negative in the same dual group. -/
def centralNegative (K : Type) [Field K] (u v : ℕ) : symplectic K u v :=
  ⟨-1, by change (-1 : Matrix (Index u v) (Index u v) K)ᵀ * form K u v * (-1) = _; simp⟩

theorem originalParameter_matrix (K : Type) [Field K] (u v : ℕ) :
    (representation K u v (originalParameter K u v)).val = parameter K u v := rfl

theorem centralNegative_matrix (K : Type) [Field K] (u v : ℕ) :
    (representation K u v (centralNegative K u v)).val = -1 := rfl

theorem centralNegative_commutes (K : Type) [Field K] (u v : ℕ)
    (g : symplectic K u v) : centralNegative K u v * g = g * centralNegative K u v := by
  apply Subtype.ext
  apply Units.ext
  change (-1 : Matrix (Index u v) (Index u v) K) * g.val.val = g.val.val * (-1)
  simp

theorem originalParameter_order (K : Type) [Field K] (u v : ℕ)
    (huv : u < v) (h2 : (2 : K) ≠ 0) : orderOf (originalParameter K u v) = 2 := by
  exact HigherBSingletonDualInvolutionR56.original_order_two u v huv h2
    (representation K u v) (representation_injective K u v)
    (originalParameter K u v) (originalParameter_matrix K u v)

theorem originalParameter_not_conjugate (K : Type) [Field K] (u v : ℕ)
    (huv : u < v) (h2 : (2 : K) ≠ 0) :
    ¬ IsConj (originalParameter K u v) (centralNegative K u v * originalParameter K u v) := by
  exact parameter_not_conjugate u v huv h2 (representation K u v)
    (originalParameter K u v) (centralNegative K u v)
    (originalParameter_matrix K u v) (centralNegative_matrix K u v)

/-- The actual dual parameter is fixed by every coefficient automorphism. -/
theorem originalParameter_coefficients (K : Type) [Field K] (u v : ℕ)
    (sigma : K ≃+* K) :
    ((representation K u v (originalParameter K u v)).val).map sigma =
      (representation K u v (originalParameter K u v)).val := by
  rw [originalParameter_matrix]
  unfold parameter
  rw [Matrix.blockDiagonal'_map _ sigma (map_zero sigma)]
  congr 1
  funext s
  cases s
  · simp only [if_neg (show ¬ (false = true) by decide), one_smul]
    change sigma.mapMatrix (1 : Matrix (Fin (2*u)) (Fin (2*u)) K) = 1
    exact map_one sigma.mapMatrix
  · simp only [if_pos rfl, ite_true, neg_one_smul]
    change sigma.mapMatrix (-1 : Matrix (Fin (2*v)) (Fin (2*v)) K) = -1
    rw [map_neg, map_one]

theorem centralNegative_coefficients (K : Type) [Field K] (u v : ℕ)
    (sigma : K ≃+* K) :
    ((representation K u v (centralNegative K u v)).val).map sigma =
      (representation K u v (centralNegative K u v)).val := by
  rw [centralNegative_matrix]
  change sigma.mapMatrix (-1 : Matrix (Index u v) (Index u v) K) = -1
  rw [map_neg, map_one]

end Feit.HigherBSingletonDualSymplecticR56
