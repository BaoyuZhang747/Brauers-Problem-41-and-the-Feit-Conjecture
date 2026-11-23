import Feit.ConjugateWeightMatrixAlgebraR7
import Feit.PermutationMatrixAutomorphismsR7
import Feit.FiniteFieldFixedMatricesR3

/-! Exact coefficient stability in both directions and the literal rational
matrix subalgebra. Every object is a concrete subalgebra of matrices over the
original field. No scalar-extension equality or descent theorem is assumed. -/

noncomputable section
namespace Feit.ConjugateWeightRationalAlgebraR7
open Matrix ConjugateWeightMatrixAlgebraR7 MatrixPermutationConjugationR3
open MatrixGraphFrobeniusR3 PermutationMatrixAutomorphismsR7

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I K)

theorem inverse_permutation (e : Equiv.Perm I) :
    permutationUnit K e⁻¹ = (permutationUnit K e)⁻¹ :=
  (Matrix.permMatrixHom (R := K) (n := I)).toHomUnits.map_inv e

theorem inverse_coefficients_equation (sigma : K ≃+* K) (e : Equiv.Perm I)
    (hh : coefficients sigma h = h * permutationUnit K e) :
    coefficients sigma.symm h = h * permutationUnit K e⁻¹ := by
  have hc : coefficients sigma.symm (coefficients sigma h) = h := by
    apply Units.ext
    ext i j
    exact sigma.symm_apply_apply (h.val i j)
  have hm := congrArg (coefficients sigma.symm) hh
  rw [hc, map_mul, coefficients_permutation] at hm
  rw [inverse_permutation]
  exact (eq_mul_inv_iff_mul_eq).mpr hm.symm

theorem inverse_fibres (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j) :
    ∀ i j, w (e⁻¹ i)=w (e⁻¹ j) ↔ w i=w j := by
  intro i j
  change w (e.symm i)=w (e.symm j) ↔ w i=w j
  simpa only [Equiv.apply_symm_apply] using
    (he (e.symm i) (e.symm j)).symm

theorem coefficients_mem_iff (sigma : K ≃+* K) (e : Equiv.Perm I)
    (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
    (hh : coefficients sigma h = h * permutationUnit K e) (X : Matrix I I K) :
    X.map sigma ∈ conjugateAlgebra K I w h ↔ X ∈ conjugateAlgebra K I w h := by
  constructor
  · intro hX
    have hb := coefficients_conjugateAlgebra K I w h sigma.symm e⁻¹
      (inverse_fibres I w e he) (inverse_coefficients_equation K I h sigma e hh)
      (X.map sigma) hX
    have hx : (X.map sigma).map sigma.symm = X := by
      ext i j
      exact sigma.symm_apply_apply (X i j)
    rw [hx] at hb
    exact hb
  · exact coefficients_conjugateAlgebra K I w h sigma e he hh X

variable (F : Type*) [Field F] [Algebra F K]

def matrixEmbedding : Matrix I I F →ₐ[F] Matrix I I K :=
  (Algebra.ofId F K).mapMatrix

def rationalAlgebra : Subalgebra F (Matrix I I F) :=
  ((conjugateAlgebra K I w h).restrictScalars F).comap (matrixEmbedding K I F)

theorem mem_rationalAlgebra (X : Matrix I I F) :
    X ∈ rationalAlgebra K I w h F ↔
      X.map (algebraMap F K) ∈ conjugateAlgebra K I w h := Iff.rfl

theorem rationalAlgebra_one : (1 : Matrix I I F) ∈ rationalAlgebra K I w h F :=
  (rationalAlgebra K I w h F).one_mem

theorem rationalAlgebra_mul (X Y : Matrix I I F)
    (hX : X ∈ rationalAlgebra K I w h F) (hY : Y ∈ rationalAlgebra K I w h F) :
    X*Y ∈ rationalAlgebra K I w h F := (rationalAlgebra K I w h F).mul_mem hX hY

theorem rational_image (X : Matrix I I K) :
    (X ∈ conjugateAlgebra K I w h ∧ ∃ Y : Matrix I I F, X=Y.map (algebraMap F K)) ↔
      ∃ Y : rationalAlgebra K I w h F, X=(Y.val).map (algebraMap F K) := by
  constructor
  · rintro ⟨hX,Y,rfl⟩
    exact ⟨⟨Y,hX⟩,rfl⟩
  · rintro ⟨Y,rfl⟩
    exact ⟨Y.property,Y.val,rfl⟩

end Feit.ConjugateWeightRationalAlgebraR7
