import Feit.RegularTraceMatrixProductR27
import Feit.RegularTraceSpecializationR27
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Basic

/-! The actual integral matrices of every canonical split column determine the
regular character over the base ring and over every specialization. Their sizes
are derived from the retained bases. No trace or dimension identity is assumed. -/
noncomputable section
open scoped TensorProduct BigOperators Matrix
namespace Feit.IntegralRegularCharacterR27
open RegularTraceSpecializationR27 RegularTraceMatrixProductR27

theorem basis_size_eq {K : Type*} [Field K] {m n : ℕ}
    (b : Module.Basis (Fin n) K (Fin m → K)) : n = m := by
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    (Module.finrank_eq_card_basis b).symm

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

def specializedMatrixAction (S : Type*) [CommRing S] [Algebra R S] {n : ℕ}
    (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) :
    S ⊗[R] A →ₐ[S] Matrix (Fin n) (Fin n) S :=
  AlgHom.liftEquiv R S A _ (((Algebra.ofId R S).mapMatrix).comp Theta)

@[simp]
theorem specializedMatrixAction_tmul (S : Type*) [CommRing S] [Algebra R S]
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) (s : S) (a : A) :
    specializedMatrixAction S Theta (s ⊗ₜ[R] a) =
      s • (Theta a).map (algebraMap R S) := rfl

theorem regularTrace_eq_integral_column_sum
    {K I : Type*} [Field K] [Algebra R K] [Fintype I]
    [Module.Free R A] [Module.Finite R A]
    (g n : I → ℕ)
    (Phi : K ⊗[R] A ≃ₐ[K] Π i, Matrix (Fin (g i)) (Fin (g i)) K)
    (b : ∀ i, Module.Basis (Fin (n i)) K (Fin (g i) → K))
    (Theta : ∀ i, A →ₐ[R] Matrix (Fin (n i)) (Fin (n i)) R)
    (hinj : Function.Injective (algebraMap R K))
    (hTheta : ∀ i a, (Theta i a).map (algebraMap R K) =
      LinearMap.toMatrix (b i) (b i) ((Phi (1 ⊗ₜ[R] a) i).mulVecLin))
    (a : A) :
    regularTrace R A a = ∑ i, (n i : R) * Matrix.trace (Theta i a) := by
  classical
  apply hinj
  rw [← regularTrace_one_tmul R A K a, regularTrace_eq_sum_column_trace g Phi]
  simp only [map_sum, map_mul, map_natCast]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg₂ (fun x y : K => x * y)
  · exact congrArg (fun j : ℕ => (j : K)) (basis_size_eq (b i)).symm
  · rw [AddMonoidHom.map_trace, hTheta]
    exact LinearMap.trace_eq_matrix_trace K (b i) _

theorem regularTrace_specialization_eq_sum
    {K I : Type*} [Field K] [Algebra R K] [Fintype I]
    [Module.Free R A] [Module.Finite R A]
    (g n : I → ℕ)
    (Phi : K ⊗[R] A ≃ₐ[K] Π i, Matrix (Fin (g i)) (Fin (g i)) K)
    (b : ∀ i, Module.Basis (Fin (n i)) K (Fin (g i) → K))
    (Theta : ∀ i, A →ₐ[R] Matrix (Fin (n i)) (Fin (n i)) R)
    (hinj : Function.Injective (algebraMap R K))
    (hTheta : ∀ i a, (Theta i a).map (algebraMap R K) =
      LinearMap.toMatrix (b i) (b i) ((Phi (1 ⊗ₜ[R] a) i).mulVecLin))
    (S : Type*) [CommRing S] [Algebra R S] (z : S ⊗[R] A) :
    regularTrace S (S ⊗[R] A) z =
      ∑ i, (n i : S) * Matrix.trace (specializedMatrixAction S (Theta i) z) := by
  classical
  have hone (a : A) : regularTrace S (S ⊗[R] A) (1 ⊗ₜ[R] a) =
      ∑ i, (n i : S) *
        Matrix.trace (specializedMatrixAction S (Theta i) (1 ⊗ₜ[R] a)) := by
    rw [regularTrace_one_tmul R A S a,
      regularTrace_eq_integral_column_sum g n Phi b Theta hinj hTheta a]
    simp only [map_sum, map_mul, map_natCast, specializedMatrixAction_tmul,
      one_smul, AddMonoidHom.map_trace]
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero, Matrix.trace_zero, mul_zero, Finset.sum_const_zero]
  | tmul s a =>
    have hz : s ⊗ₜ[R] a = s • (1 ⊗ₜ[R] a : S ⊗[R] A) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hz, map_smul, hone]
    simp only [map_smul, Matrix.trace_smul, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_left_comm s (n i : S) _
  | add x y hx hy =>
    simp only [map_add, Matrix.trace_add, mul_add, Finset.sum_add_distrib, hx, hy]

end Feit.IntegralRegularCharacterR27
