import Feit.RegularTraceSpecializationR27
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Matrix.Basis

/-! The regular trace of a prescribed split algebra is the dimension-weighted
sum of its actual column traces. Matrix units prove coefficient uniqueness.
This does not supply residue multiplicities or specialization identities. -/
noncomputable section
open scoped BigOperators Matrix
namespace Feit.RegularTraceMatrixProductR27
open RegularTraceSpecializationR27

variable {R I : Type*} [CommRing R] [Fintype I] (d : I → ℕ)

theorem regularTrace_matrixProduct
    (x : Π i, Matrix (Fin (d i)) (Fin (d i)) R) :
    regularTrace R (Π i, Matrix (Fin (d i)) (Fin (d i)) R) x =
      ∑ i, (d i : R) * Matrix.trace (x i) := by
  classical
  let b : Module.Basis (Σ i, Σ _j : Fin (d i), Fin (d i)) R
      (Π i, Matrix (Fin (d i)) (Fin (d i)) R) :=
    Pi.basis fun i => Pi.basis fun _j : Fin (d i) => Pi.basisFun R (Fin (d i))
  have hdiag (v : Σ i, Σ _j : Fin (d i), Fin (d i)) :
      LinearMap.toMatrix b b (Algebra.lmul R _ x) v v = x v.1 v.2.1 v.2.1 := by
    rcases v with ⟨i, j, k⟩
    rw [LinearMap.toMatrix_apply]
    change (b.repr (x * b ⟨i, j, k⟩)) ⟨i, j, k⟩ = x i j j
    change (Pi.basisFun R (Fin (d i))).repr ((x * b ⟨i, j, k⟩) i j) k = x i j j
    rw [Pi.basisFun_repr R (Fin (d i))]
    have hb : b ⟨i, j, k⟩ = Pi.single i
        (Matrix.of ((Pi.basis fun _j : Fin (d i) => Pi.basisFun R (Fin (d i))) ⟨j, k⟩)) :=
      Pi.basis_apply (fun i => Pi.basis fun _j : Fin (d i) =>
        Pi.basisFun R (Fin (d i))) ⟨i, j, k⟩
    rw [hb, Pi.mul_apply, Pi.single_eq_same]
    change (x i * Matrix.of ((Pi.basis fun _j : Fin (d i) =>
      Pi.basisFun R (Fin (d i))) ⟨j, k⟩)) j k = x i j j
    have hj : (Pi.basis fun _j : Fin (d i) => Pi.basisFun R (Fin (d i))) ⟨j, k⟩ =
        Pi.single j (Pi.basisFun R (Fin (d i)) k) :=
      Pi.basis_apply (fun _j : Fin (d i) => Pi.basisFun R (Fin (d i))) ⟨j, k⟩
    rw [hj, Pi.basisFun_apply R (Fin (d i))]
    change (x i * Matrix.of (Pi.single j (Pi.single k (1 : R)))) j k = x i j j
    rw [← Matrix.single_eq_of_single_single]
    simp only [Matrix.mul_single_apply_same, mul_one]
  rw [regularTrace_apply, LinearMap.trace_eq_matrix_trace R b]
  simp only [Matrix.trace, Matrix.diag_apply, hdiag]
  rw [Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

variable {A : Type*} [Ring A] [Algebra R A]
  (Phi : A ≃ₐ[R] Π i, Matrix (Fin (d i)) (Fin (d i)) R)

theorem regularTrace_split (a : A) :
    regularTrace R A a = ∑ i, (d i : R) * Matrix.trace (Phi a i) := by
  rw [← regularTrace_algEquiv R A Phi a]
  exact regularTrace_matrixProduct d (Phi a)

theorem regularTrace_eq_sum_column_trace (a : A) :
    regularTrace R A a = ∑ i, (d i : R) *
      LinearMap.trace R (Fin (d i) → R) ((Phi a i).mulVecLin) := by
  rw [regularTrace_split d Phi a]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.toLin'_apply', Matrix.trace_toLin'_eq]

theorem column_trace_coefficients_unique (hd : ∀ i, 0 < d i)
    (u v : I → R)
    (h : ∀ a : A, (∑ i, u i * Matrix.trace (Phi a i)) =
      ∑ i, v i * Matrix.trace (Phi a i)) : u = v := by
  classical
  funext j
  let k : Fin (d j) := ⟨0, hd j⟩
  let a : A := Phi.symm (Pi.single j (Matrix.single k k (1 : R)))
  have heval (w : I → R) : (∑ i, w i * Matrix.trace (Phi a i)) = w j := by
    dsimp only [a]
    rw [Phi.apply_symm_apply, Finset.sum_eq_single j]
    · simp [Matrix.trace]
    · intro i _ hij
      rw [Pi.single_eq_of_ne hij, Matrix.trace_zero, mul_zero]
    · simp
  exact (heval u).symm.trans ((h a).trans (heval v))

end Feit.RegularTraceMatrixProductR27
