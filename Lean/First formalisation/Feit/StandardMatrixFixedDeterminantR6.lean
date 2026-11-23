import Feit.GeneralLinearCentralizerDeterminantR6
import Feit.StandardLinearAutomorphismsR3

/-! Exact determinant covariance and fixed diagonal lifts for coefficient and
inverse-transpose coefficient actions. A literal prescribed diagonal entry
provides every fixed determinant; no Lang or finite-field input is used. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardMatrixFixedDeterminantR6
open Matrix MatrixGraphFrobeniusR3 GeneralLinearCentralizerDeterminantR6

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]

def scalarCoefficients (σ : K ≃+* K) : MulAut Kˣ := Units.mapEquiv σ.toMulEquiv

def scalarInverseCoefficients (σ : K ≃+* K) : MulAut Kˣ :=
  (scalarCoefficients K σ).trans (MulEquiv.inv Kˣ)

theorem coefficients_det (σ : K ≃+* K) (g : GeneralLinearGroup I K) :
    GeneralLinearGroup.det (coefficients σ g)=
      scalarCoefficients K σ (GeneralLinearGroup.det g) :=
  Units.ext ((σ.toRingHom.map_det g.val).symm)

theorem inverseTranspose_det (g : GeneralLinearGroup I K) :
    GeneralLinearGroup.det (inverseTranspose g)=(GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change g.inv.transpose.det=↑((GeneralLinearGroup.det g)⁻¹)
  rw [Matrix.det_transpose]
  exact congrArg Units.val (map_inv GeneralLinearGroup.det g)

theorem inverseCoefficients_det (σ : K ≃+* K) (g : GeneralLinearGroup I K) :
    GeneralLinearGroup.det (((coefficients σ).trans inverseTranspose) g)=
      scalarInverseCoefficients K σ (GeneralLinearGroup.det g) := by
  change GeneralLinearGroup.det (inverseTranspose (coefficients σ g))=_
  rw [inverseTranspose_det,coefficients_det]
  rfl

theorem diagonal_det (i₀ : I) (u : Kˣ) :
    GeneralLinearGroup.det (diagonalUnit I K i₀ u)=u :=
  determinant_section I (fun _ => 0) K i₀ u

theorem coefficients_diagonal (σ : K ≃+* K) (i₀ : I) (u : Kˣ) :
    coefficients σ (diagonalUnit I K i₀ u)=
      diagonalUnit I K i₀ (scalarCoefficients K σ u) := by
  apply Units.ext
  ext i j
  by_cases hij : i=j
  · subst j
    by_cases hi : i=i₀ <;> simp [diagonalUnit,Matrix.diagonal_apply,scalarCoefficients,hi]
  · simp [diagonalUnit,Matrix.diagonal_apply,scalarCoefficients,hij]

theorem inverseTranspose_diagonal (i₀ : I) (u : Kˣ) :
    inverseTranspose (diagonalUnit I K i₀ u)=diagonalUnit I K i₀ u⁻¹ := by
  apply Units.ext
  exact Matrix.diagonal_transpose _

theorem fixed_linear_determinant (σ : K ≃+* K) (i₀ : I) (u : Kˣ)
    (hu : scalarCoefficients K σ u=u) :
    ∃ g : GeneralLinearGroup I K,coefficients σ g=g ∧ GeneralLinearGroup.det g=u := by
  refine ⟨diagonalUnit I K i₀ u,?_,diagonal_det K I i₀ u⟩
  rw [coefficients_diagonal,hu]

theorem fixed_unitary_determinant (σ : K ≃+* K) (i₀ : I) (u : Kˣ)
    (hu : scalarInverseCoefficients K σ u=u) :
    ∃ g : GeneralLinearGroup I K,
      ((coefficients σ).trans inverseTranspose) g=g ∧ GeneralLinearGroup.det g=u := by
  refine ⟨diagonalUnit I K i₀ u,?_,diagonal_det K I i₀ u⟩
  change inverseTranspose (coefficients σ (diagonalUnit I K i₀ u))=_
  rw [coefficients_diagonal,inverseTranspose_diagonal]
  exact congrArg (diagonalUnit I K i₀) hu

end Feit.StandardMatrixFixedDeterminantR6
