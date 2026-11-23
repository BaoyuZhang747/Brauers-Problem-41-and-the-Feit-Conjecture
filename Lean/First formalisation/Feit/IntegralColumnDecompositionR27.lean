import Feit.IntegralRegularCharacterR27
import Feit.MatrixProductActionTraceR27
import Feit.RegularTraceMatrixProductR27
import Feit.PositiveDecompositionRigidityR27

/-! The actual specialized column actions define a decomposition matrix by
matrix-unit range dimensions. Both dimension identities and its support
bijection are derived; no decomposition or trace identity is an input. -/
noncomputable section
open scoped TensorProduct BigOperators Matrix
namespace Feit.IntegralColumnDecompositionR27
open IntegralRegularCharacterR27 RegularTraceSpecializationR27
  RegularTraceMatrixProductR27

variable {R A S J : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Field S] [Algebra R S] [Fintype J] [DecidableEq J]

def specializedProductAction (s : J → ℕ)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S)
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) :
    (Π j, Matrix (Fin (s j)) (Fin (s j)) S) →ₐ[S] Module.End S (Fin n → S) :=
  Matrix.toLinAlgEquiv'.toAlgHom.comp
    ((specializedMatrixAction S Theta).comp Psi.symm.toAlgHom)

theorem specializedProductAction_apply (s : J → ℕ)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S)
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R)
    (x : Π j, Matrix (Fin (s j)) (Fin (s j)) S) :
    specializedProductAction s Psi Theta x =
      Matrix.toLinAlgEquiv' (specializedMatrixAction S Theta (Psi.symm x)) := rfl

def decompositionMultiplicity (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S)
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) (j : J) : ℕ :=
  MatrixProductActionTraceR27.multiplicity (fun j => Fin (s j))
    (specializedProductAction s Psi Theta) (fun j => ⟨0, hs j⟩) j

theorem specializedTrace_eq_sum (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S)
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) (z : S ⊗[R] A) :
    Matrix.trace (specializedMatrixAction S Theta z) =
      ∑ j, (decompositionMultiplicity s hs Psi Theta j : S) * Matrix.trace (Psi z j) := by
  have h := MatrixProductActionTraceR27.trace_eq_sum (fun j => Fin (s j))
    (specializedProductAction s Psi Theta) (fun j => ⟨0, hs j⟩) (Psi z)
  change LinearMap.trace S (Fin n → S)
    ((specializedMatrixAction S Theta (Psi.symm (Psi z))).toLin') = _ at h
  rw [Psi.symm_apply_apply, Matrix.trace_toLin'_eq] at h
  exact h

theorem decomposition_row_dimension [CharZero S]
    (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S)
    {n : ℕ} (Theta : A →ₐ[R] Matrix (Fin n) (Fin n) R) :
    n = ∑ j, decompositionMultiplicity s hs Psi Theta j * s j := by
  simpa only [decompositionMultiplicity, Module.finrank_pi, Fintype.card_fin] using
    (MatrixProductActionTraceR27.finrank_eq_sum (fun j => Fin (s j))
      (specializedProductAction s Psi Theta) (fun j => ⟨0, hs j⟩))

theorem decomposition_column_dimension
    {K I : Type*} [Field K] [Algebra R K] [Fintype I] [CharZero S]
    [Module.Free R A] [Module.Finite R A]
    (g n : I → ℕ)
    (Phi : K ⊗[R] A ≃ₐ[K] Π i, Matrix (Fin (g i)) (Fin (g i)) K)
    (b : ∀ i, Module.Basis (Fin (n i)) K (Fin (g i) → K))
    (Theta : ∀ i, A →ₐ[R] Matrix (Fin (n i)) (Fin (n i)) R)
    (hinj : Function.Injective (algebraMap R K))
    (hTheta : ∀ i a, (Theta i a).map (algebraMap R K) =
      LinearMap.toMatrix (b i) (b i) ((Phi (1 ⊗ₜ[R] a) i).mulVecLin))
    (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S) (j : J) :
    s j = ∑ i, decompositionMultiplicity s hs Psi (Theta i) j * n i := by
  classical
  have hcoeff : (fun j => (s j : S)) =
      (fun j => ∑ i, (n i : S) * (decompositionMultiplicity s hs Psi (Theta i) j : S)) := by
    apply column_trace_coefficients_unique s Psi hs
    intro z
    calc
      (∑ j, (s j : S) * Matrix.trace (Psi z j)) = regularTrace S (S ⊗[R] A) z :=
        (regularTrace_split s Psi z).symm
      _ = ∑ i, (n i : S) * Matrix.trace (specializedMatrixAction S (Theta i) z) :=
        regularTrace_specialization_eq_sum g n Phi b Theta hinj hTheta S z
      _ = ∑ i, (n i : S) *
          ∑ j, (decompositionMultiplicity s hs Psi (Theta i) j : S) * Matrix.trace (Psi z j) := by
        simp_rw [specializedTrace_eq_sum s hs Psi]
      _ = ∑ j, (∑ i, (n i : S) * (decompositionMultiplicity s hs Psi (Theta i) j : S)) *
          Matrix.trace (Psi z j) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        exact (mul_assoc (n i : S)
          (decompositionMultiplicity s hs Psi (Theta i) j : S) (Matrix.trace (Psi z j))).symm
  apply Nat.cast_injective (R := S)
  rw [Nat.cast_sum]
  simp only [Nat.cast_mul]
  exact (congrFun hcoeff j).trans (Finset.sum_congr rfl (fun i _ => mul_comm _ _))

theorem exists_equiv_of_integral_columns
    {K I : Type*} [Field K] [Algebra R K] [Fintype I] [CharZero S]
    [Module.Free R A] [Module.Finite R A]
    (g n : I → ℕ) (hg : ∀ i, 0 < g i)
    (Phi : K ⊗[R] A ≃ₐ[K] Π i, Matrix (Fin (g i)) (Fin (g i)) K)
    (b : ∀ i, Module.Basis (Fin (n i)) K (Fin (g i) → K))
    (Theta : ∀ i, A →ₐ[R] Matrix (Fin (n i)) (Fin (n i)) R)
    (hinj : Function.Injective (algebraMap R K))
    (hTheta : ∀ i a, (Theta i a).map (algebraMap R K) =
      LinearMap.toMatrix (b i) (b i) ((Phi (1 ⊗ₜ[R] a) i).mulVecLin))
    (s : J → ℕ) (hs : ∀ j, 0 < s j)
    (Psi : S ⊗[R] A ≃ₐ[S] Π j, Matrix (Fin (s j)) (Fin (s j)) S) :
    ∃ e : I ≃ J,
      (∀ i j, decompositionMultiplicity s hs Psi (Theta i) j = if e i = j then 1 else 0) ∧
      (∀ i, n i = s (e i)) ∧ ∀ i, g i = s (e i) := by
  classical
  have hn (i : I) : n i = g i := basis_size_eq (b i)
  have hpos (i : I) : 0 < n i := by rw [hn i]; exact hg i
  obtain ⟨e, he, hdim⟩ := PositiveDecompositionRigidityR27.exists_equiv_of_dimension_identities
    (fun i j => decompositionMultiplicity s hs Psi (Theta i) j) n s hpos hs
    (fun i => decomposition_row_dimension s hs Psi (Theta i))
    (decomposition_column_dimension g n Phi b Theta hinj hTheta s hs Psi)
  refine ⟨e, ?_, hdim, fun i => (hn i).symm.trans (hdim i)⟩
  intro i j
  by_cases hij : e i = j
  · simpa only [if_pos hij] using he i j
  · simpa only [if_neg hij] using he i j

end Feit.IntegralColumnDecompositionR27
