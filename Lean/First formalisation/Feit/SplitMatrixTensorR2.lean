import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Pi

/-! Actual tensor closure of split matrix decompositions, for the tensor
paragraph of `red:positive-hecke`. The maps are genuine algebra equivalences
with literal Kronecker values on pure tensors. No Hecke presentation or
semisimplicity assertion is supplied by this component. -/

noncomputable section
open TensorProduct
open scoped Kronecker
namespace Feit.SplitMatrixTensorR2

variable (k : Type*) [CommSemiring k]

/-- The actual Kronecker algebra equivalence, over any commutative semiring. -/
def matrixTensor (n m : Type*) [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] :
    Matrix n n k ⊗[k] Matrix m m k ≃ₐ[k] Matrix (n × m) (n × m) k :=
  Matrix.kroneckerAlgEquiv n m k

@[simp] theorem matrixTensor_tmul {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (x : Matrix n n k) (y : Matrix m m k) :
    matrixTensor k n m (x ⊗ₜ[k] y) = x ⊗ₖ y := rfl

@[simp] theorem matrixTensor_entry {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (x : Matrix n n k) (y : Matrix m m k)
    (i j : n × m) : matrixTensor k n m (x ⊗ₜ[k] y) i j = x i.1 j.1 * y i.2 j.2 := rfl

section Products
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (A : ι → Type*) (B : κ → Type*)
  [∀ i, Semiring (A i)] [∀ j, Semiring (B j)]
  [∀ i, Algebra k (A i)] [∀ j, Algebra k (B j)]

/-- Tensor product distributes over an actual finite product on the left. -/
def productTensor (C : Type*) [Semiring C] [Algebra k C] :
    (∀ i, A i) ⊗[k] C ≃ₐ[k] ∀ i, A i ⊗[k] C :=
  (Algebra.TensorProduct.comm k (∀ i, A i) C).trans
    ((Algebra.TensorProduct.piRight k k C A).trans
      (AlgEquiv.piCongrRight fun i => Algebra.TensorProduct.comm k C (A i)))

@[simp] theorem productTensor_tmul (C : Type*) [Semiring C] [Algebra k C]
    (x : ∀ i, A i) (y : C) (i : ι) :
    productTensor k A C (x ⊗ₜ[k] y) i = x i ⊗ₜ[k] y := rfl

/-- The actual product of the two sets of simple factors. -/
def uncurry (C : ι → κ → Type*) [∀ i j, Semiring (C i j)]
    [∀ i j, Algebra k (C i j)] :
    (∀ i j, C i j) ≃ₐ[k] ∀ p : ι × κ, C p.1 p.2 where
  toFun f p := f p.1 p.2
  invFun f i j := f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The genuine tensor product of two finite products of algebras. -/
def productTensorProduct :
    (∀ i, A i) ⊗[k] (∀ j, B j) ≃ₐ[k] ∀ p : ι × κ, A p.1 ⊗[k] B p.2 :=
  (productTensor k A (∀ j, B j)).trans
    ((AlgEquiv.piCongrRight fun i => Algebra.TensorProduct.piRight k k (A i) B).trans
      (uncurry k (fun i j => A i ⊗[k] B j)))

@[simp] theorem productTensorProduct_tmul (x : ∀ i, A i) (y : ∀ j, B j) (p : ι × κ) :
    productTensorProduct k A B (x ⊗ₜ[k] y) p = x p.1 ⊗ₜ[k] y p.2 := rfl

end Products

section MatrixProducts
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (n : ι → Type*) (m : κ → Type*)
  [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]

/-- Tensoring two actual finite products of split matrix algebras gives
the actual finite product indexed by pairs of factors. -/
def matrixProductTensor :
    (∀ i, Matrix (n i) (n i) k) ⊗[k] (∀ j, Matrix (m j) (m j) k) ≃ₐ[k]
      ∀ p : ι × κ, Matrix (n p.1 × m p.2) (n p.1 × m p.2) k :=
  (productTensorProduct k (fun i => Matrix (n i) (n i) k)
    (fun j => Matrix (m j) (m j) k)).trans
      (AlgEquiv.piCongrRight fun p => matrixTensor k (n p.1) (m p.2))

@[simp] theorem matrixProductTensor_tmul
    (x : ∀ i, Matrix (n i) (n i) k) (y : ∀ j, Matrix (m j) (m j) k) (p : ι × κ) :
    matrixProductTensor k n m (x ⊗ₜ[k] y) p = x p.1 ⊗ₖ y p.2 := rfl

/-- Transport the preceding construction along the supplied genuine split
decompositions; the tensor product itself is never an assumed split form. -/
def tensorOfDecompositions {A B : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B]
    (eA : A ≃ₐ[k] ∀ i, Matrix (n i) (n i) k)
    (eB : B ≃ₐ[k] ∀ j, Matrix (m j) (m j) k) :
    A ⊗[k] B ≃ₐ[k] ∀ p : ι × κ,
      Matrix (n p.1 × m p.2) (n p.1 × m p.2) k :=
  (Algebra.TensorProduct.congr eA eB).trans (matrixProductTensor k n m)

@[simp] theorem tensorOfDecompositions_tmul {A B : Type*} [Semiring A] [Algebra k A]
    [Semiring B] [Algebra k B]
    (eA : A ≃ₐ[k] ∀ i, Matrix (n i) (n i) k)
    (eB : B ≃ₐ[k] ∀ j, Matrix (m j) (m j) k) (x : A) (y : B) (p : ι × κ) :
    tensorOfDecompositions k n m eA eB (x ⊗ₜ[k] y) p = eA x p.1 ⊗ₖ eB y p.2 := rfl

end MatrixProducts
end Feit.SplitMatrixTensorR2
