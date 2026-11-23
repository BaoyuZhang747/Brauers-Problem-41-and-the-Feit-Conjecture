import Feit.SplitMatrixTensorR2
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite tensor products of actual split matrix-product algebras. The model
is an explicit iteration of the genuine algebra tensor product over a `Fin n`
family, with empty tensor the coefficient ring. Every output factor is indexed
by one input factor at each position; its matrix size is the product of the
chosen input sizes. The equivalence is constructed by finite induction from
the checked binary distribution/Kronecker maps, not assumed.

`AlgCat` only bundles each supplied actual algebra and its existing instances.
This module introduces no published input and no Hecke-specific basis result.
-/

noncomputable section
set_option maxHeartbeats 800000
open scoped TensorProduct
universe u
namespace Feit.FiniteSplitTensorR2

variable (k : Type u) [CommRing k]

/-- An explicit right-associated finite tensor product, including its unit. -/
def iterated : (n : ℕ) → (Fin n → AlgCat.{u} k) → AlgCat.{u} k
  | 0, _ => AlgCat.of k k
  | n + 1, A => AlgCat.of k ((A 0) ⊗[k] (iterated n (fun i => A i.succ)))

@[simp] theorem iterated_zero (A : Fin 0 → AlgCat.{u} k) :
    iterated k 0 A = AlgCat.of k k := rfl

@[simp] theorem iterated_succ (n : ℕ) (A : Fin (n + 1) → AlgCat.{u} k) :
    iterated k (n + 1) A = AlgCat.of k ((A 0) ⊗[k] (iterated k n (fun i => A i.succ))) := rfl

/-- Literal pure tensors in the chosen iteration. -/
def pureTensor : (n : ℕ) → (A : Fin n → AlgCat.{u} k) → (∀ i, A i) → iterated k n A
  | 0, _, _ => 1
  | n + 1, A, x => x 0 ⊗ₜ[k] pureTensor n (fun i => A i.succ) (fun i => x i.succ)

/-- The one-row matrix equivalence for the supplied finite enumeration. -/
def uniqueMatrix (J : Type*) [Fintype J] [DecidableEq J] [Unique J] :
    Matrix J J k ≃ₐ[k] k where
  toFun M := M default default
  invFun a := fun _ _ => a
  left_inv M := by
    ext i j
    simp [Subsingleton.elim i default, Subsingleton.elim j default]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  commutes' a := by simp [Algebra.algebraMap_eq_smul_one]

section Decomposition

/-- The actual finite tensor decomposition, with matrix rows indexed by
tuples of the component row indices. -/
def decomposition (n : ℕ) (A : Fin n → AlgCat.{u} k)
    (I : Fin n → Type u) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (d : ∀ i, I i → ℕ)
    (e : ∀ i, A i ≃ₐ[k] ∀ j : I i, Matrix (Fin (d i j)) (Fin (d i j)) k) :
    iterated k n A ≃ₐ[k] ∀ f : ∀ i, I i,
      Matrix (∀ i, Fin (d i (f i))) (∀ i, Fin (d i (f i))) k := by
  classical
  cases n with
  | zero =>
    exact ((AlgEquiv.piCongrRight fun f : ∀ i : Fin 0, I i =>
      (uniqueMatrix k (∀ i, Fin (d i (f i))) : Matrix (∀ i, Fin (d i (f i)))
        (∀ i, Fin (d i (f i))) k ≃ₐ[k] k)).trans
      (AlgEquiv.funUnique k (∀ i : Fin 0, I i) k)).symm
  | succ n =>
    let et := decomposition n (fun i => A i.succ) (fun i => I i.succ)
      (fun i => d i.succ) (fun i => e i.succ)
    let eb := SplitMatrixTensorR2.tensorOfDecompositions k
      (fun j : I 0 => Fin (d 0 j))
      (fun f : ∀ i : Fin n, I i.succ => ∀ i, Fin (d i.succ (f i))) (e 0) et
    refine eb.trans ((AlgEquiv.piCongrLeft' k _ (Fin.consEquiv I)).trans ?_)
    exact AlgEquiv.piCongrRight fun f =>
      Matrix.reindexAlgEquiv k k (Fin.consEquiv (fun i => Fin (d i (f i))))
termination_by n

/-- The constructed map is the iterated Kronecker map on actual pure tensors. -/
theorem decomposition_pureTensor (n : ℕ) (A : Fin n → AlgCat.{u} k)
    (I : Fin n → Type u) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (d : ∀ i, I i → ℕ)
    (e : ∀ i, A i ≃ₐ[k] ∀ j : I i, Matrix (Fin (d i j)) (Fin (d i j)) k)
    (x : ∀ i, A i) (f : ∀ i, I i) (r s : ∀ i, Fin (d i (f i))) :
    decomposition k n A I d e (pureTensor k n A x) f r s =
      ∏ i, e i (x i) (f i) (r i) (s i) := by
  classical
  cases n with
  | zero =>
    rw [decomposition]
    change (1 : k) = ∏ i : Fin 0, e i (x i) (f i) (r i) (s i)
    simp
  | succ n =>
    rw [decomposition]
    change e 0 (x 0) (f 0) (r 0) (s 0) *
      decomposition k n (fun i => A i.succ) (fun i => I i.succ)
        (fun i => d i.succ) (fun i => e i.succ)
        (pureTensor k n (fun i => A i.succ) (fun i => x i.succ))
        (fun i => f i.succ) (fun i => r i.succ) (fun i => s i.succ) = _
    rw [decomposition_pureTensor]
    exact (Fin.prod_univ_succ (fun i => e i (x i) (f i) (r i) (s i))).symm
termination_by n

/-- The matrix dimension is the literal product of the chosen dimensions. -/
theorem card_rows {n : ℕ} (I : Fin n → Type u) (d : ∀ i, I i → ℕ) (f : ∀ i, I i) :
    Fintype.card (∀ i, Fin (d i (f i))) = ∏ i, d i (f i) := by
  simp [Fintype.card_pi]

def rowEquivFin {n : ℕ} (I : Fin n → Type u) (d : ∀ i, I i → ℕ) (f : ∀ i, I i) :
    (∀ i, Fin (d i (f i))) ≃ Fin (∏ i, d i (f i)) :=
  (Fintype.equivFin _).trans (finCongr (card_rows I d f))

/-- Finite tensor closure as an actual product of full rational-sized matrix
algebras, with the exact product dimension at every factor. -/
def decompositionFin (n : ℕ) (A : Fin n → AlgCat.{u} k)
    (I : Fin n → Type u) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    (d : ∀ i, I i → ℕ)
    (e : ∀ i, A i ≃ₐ[k] ∀ j : I i, Matrix (Fin (d i j)) (Fin (d i j)) k) :
    iterated k n A ≃ₐ[k] ∀ f : ∀ i, I i,
      Matrix (Fin (∏ i, d i (f i))) (Fin (∏ i, d i (f i))) k :=
  (decomposition k n A I d e).trans
    (AlgEquiv.piCongrRight fun f => Matrix.reindexAlgEquiv k k (rowEquivFin I d f))

end Decomposition
end Feit.FiniteSplitTensorR2
