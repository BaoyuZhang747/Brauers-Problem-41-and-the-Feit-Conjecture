import Feit.StableHeckeInvolutionInputR29
import Mathlib.Data.Matrix.Basis

/-! Scalar extension of the same stable Hecke matrix action. The rational
splitting and diagram are unchanged. This transports the supplied unit and
its inner-action equation; it supplies no new stable-module existence input. -/
noncomputable section
open scoped TensorProduct
namespace Feit.StableHeckeScalarTransportR29
open StandardMatrixProductCornerR2 RationalMatrixBaseChangeR2
open StableHeckeInvolutionInputR29

variable {k K A ι : Type*} [Field k] [CharZero k] [Field K] [CharZero K]
  [Ring A] [Algebra ℚ A] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (e : k →ₐ[ℚ] K) (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n)
  (theta : A ≃ₐ[ℚ] A)

def mapProduct : MatrixProduct (K := k) n →+* MatrixProduct (K := K) n where
  toFun x i := e.toRingHom.mapMatrix (x i)
  map_zero' := funext fun i => map_zero e.toRingHom.mapMatrix
  map_one' := funext fun i => map_one e.toRingHom.mapMatrix
  map_add' x y := funext fun i => map_add e.toRingHom.mapMatrix (x i) (y i)
  map_mul' x y := funext fun i => map_mul e.toRingHom.mapMatrix (x i) (y i)

def tensorTransfer : k ⊗[ℚ] A →ₐ[ℚ] K ⊗[ℚ] A :=
  Algebra.TensorProduct.map e (AlgHom.id ℚ A)

theorem split_transfer (y : k ⊗[ℚ] A) :
    splitBaseChange K n eA (tensorTransfer e y) =
      mapProduct n e (splitBaseChange k n eA y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c a =>
      funext i
      ext r s
      change e c * algebraMap ℚ K (eA a i r s) =
        e (c * algebraMap ℚ k (eA a i r s))
      rw [map_mul, e.commutes]

theorem tensor_diagram_transfer (y : k ⊗[ℚ] A) :
    tensorTransfer e
      (Algebra.TensorProduct.congr (AlgEquiv.refl : k ≃ₐ[k] k) theta y) =
      Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) theta
        (tensorTransfer e y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul c a => rfl

theorem scalarDiagram_transfer (x : MatrixProduct (K := k) n) :
    scalarDiagram K n eA theta (mapProduct n e x) =
      mapProduct n e (scalarDiagram k n eA theta x) := by
  obtain ⟨y, rfl⟩ := (splitBaseChange k n eA).surjective x
  rw [← split_transfer n e eA y]
  simp only [scalarDiagram, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rw [← tensor_diagram_transfer e theta y]
  exact split_transfer n e eA _

theorem mapProduct_single (i : ι) (M : Matrix (n i) (n i) k) :
    mapProduct n e (Pi.single i M) = Pi.single i (e.toRingHom.mapMatrix M) := by
  funext j
  by_cases h : j = i
  · subst j; simp [mapProduct]
  · simp [mapProduct, h, Ne.symm h]

def mapUnit (i : ι) (J : (Matrix (n i) (n i) k)ˣ) :
    (Matrix (n i) (n i) K)ˣ := Units.map e.toRingHom.mapMatrix.toMonoidHom J

theorem mapUnit_square (i : ι) (J : (Matrix (n i) (n i) k)ˣ) (hJ : J ^ 2 = 1) :
    mapUnit n e i J ^ 2 = 1 := by
  change (Units.map e.toRingHom.mapMatrix.toMonoidHom J) ^ 2 = 1
  rw [← map_pow, hJ, map_one]

theorem inner_on_mapped_matrix (i : ι) (J : (Matrix (n i) (n i) k)ˣ)
    (hJ : ∀ M : Matrix (n i) (n i) k,
      scalarDiagram k n eA theta (Pi.single i M) = Pi.single i (J.val * M * J.inv))
    (M : Matrix (n i) (n i) k) :
    scalarDiagram K n eA theta (Pi.single i (e.toRingHom.mapMatrix M)) =
      Pi.single i ((mapUnit n e i J).val * e.toRingHom.mapMatrix M *
        (mapUnit n e i J).inv) := by
  rw [← mapProduct_single, scalarDiagram_transfer, hJ, mapProduct_single]
  change (Pi.single i (e.toRingHom.mapMatrix (J.val * M * J.inv)) :
    MatrixProduct (K := K) n) = _
  rw [map_mul, map_mul]
  rfl

theorem inner_all_matrices (i : ι) (J : (Matrix (n i) (n i) k)ˣ)
    (hJ : ∀ M : Matrix (n i) (n i) k,
      scalarDiagram k n eA theta (Pi.single i M) = Pi.single i (J.val * M * J.inv))
    (M : Matrix (n i) (n i) K) :
    scalarDiagram K n eA theta (Pi.single i M) =
      Pi.single i ((mapUnit n e i J).val * M * (mapUnit n e i J).inv) := by
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hM hN =>
      rw [Pi.single_add, map_add, hM, hN, mul_add, add_mul, Pi.single_add]
  | h_std_basis r s c =>
      have h := inner_on_mapped_matrix n e eA theta i J hJ (Matrix.single r s 1)
      have hm : e.toRingHom.mapMatrix (Matrix.single r s (1 : k)) =
          Matrix.single r s (1 : K) := by
        change (Matrix.single r s (1 : k)).map e = _
        rw [Matrix.map_single, map_one]
      rw [hm] at h
      have hs : Matrix.single r s c = c • Matrix.single r s (1 : K) := by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      rw [hs, Pi.single_smul, map_smul, h, mul_smul_comm, smul_mul_assoc, Pi.single_smul]

end Feit.StableHeckeScalarTransportR29
