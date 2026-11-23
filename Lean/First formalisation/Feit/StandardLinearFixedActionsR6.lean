import Feit.StandardLinearFixedPointsR6

/-! Actual field and inverse-transpose actions on the standard Frobenius
fixed matrices. The original finite-field actions commute with the SAME
coefficient embedding whenever the given field automorphism extends the
original one. No action-comparison, Lang or source-character input is used. -/

noncomputable section
namespace Feit.StandardLinearFixedActionsR6
open Matrix MatrixGraphFrobeniusR3 FiniteFieldFixedMatricesR3
open FiniteClassicalLangStatementR6 StandardLinearFixedPointsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem coefficients_frobenius (sigma : L ≃+* L) (g : GeneralLinearGroup (Fin n) L) :
    linearFrobenius F L n (coefficients sigma g) =
      coefficients sigma (linearFrobenius F L n g) := by
  apply Units.ext
  ext i j
  change qFrobeniusEquiv F L (sigma (g.val i j)) = sigma (qFrobeniusEquiv F L (g.val i j))
  simp only [qFrobeniusEquiv_apply, map_pow]

theorem graph_frobenius (g : GeneralLinearGroup (Fin n) L) :
    linearFrobenius F L n (inverseTranspose g) =
      inverseTranspose (linearFrobenius F L n g) := by
  apply Units.ext
  rfl

theorem coefficients_fixed_iff (sigma : L ≃+* L) (g : GeneralLinearGroup (Fin n) L) :
    coefficients sigma g ∈ fixedGL F L n ↔ g ∈ fixedGL F L n := by
  rw [mem_fixedGL, mem_fixedGL, coefficients_frobenius]
  exact (coefficients sigma).injective.eq_iff

theorem graph_fixed_iff (g : GeneralLinearGroup (Fin n) L) :
    inverseTranspose g ∈ fixedGL F L n ↔ g ∈ fixedGL F L n := by
  rw [mem_fixedGL, mem_fixedGL, graph_frobenius]
  exact inverseTranspose.injective.eq_iff

theorem equiv_graph (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n (inverseTranspose g)).val =
      inverseTranspose (equiv F L n g).val := by
  apply Units.ext
  rfl

theorem equiv_coefficients (tau : F ≃+* F) (sigma : L ≃+* L)
    (hSigma : ∀ x, sigma (algebraMap F L x) = algebraMap F L (tau x))
    (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n (coefficients tau g)).val =
      coefficients sigma (equiv F L n g).val := by
  apply Units.ext
  ext i j
  exact (hSigma (g.val i j)).symm

theorem equiv_graph_coefficients (tau : F ≃+* F) (sigma : L ≃+* L)
    (hSigma : ∀ x, sigma (algebraMap F L x) = algebraMap F L (tau x))
    (g : GeneralLinearGroup (Fin n) F) :
    (equiv F L n (inverseTranspose (coefficients tau g))).val =
      inverseTranspose (coefficients sigma (equiv F L n g).val) := by
  rw [equiv_graph, equiv_coefficients F L n tau sigma hSigma]

theorem specialEquiv_graph (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n (StandardLinearAutomorphismsR3.graph F (Fin n) g)).val =
      inverseTranspose (specialEquiv F L n g).val := by
  change (equiv F L n (SpecialLinearGroup.toGL
    (StandardLinearAutomorphismsR3.graph F (Fin n) g))).val = _
  rw [StandardLinearAutomorphismsR3.toGL_graph, equiv_graph]
  rfl

theorem specialEquiv_coefficients (tau : F ≃+* F) (sigma : L ≃+* L)
    (hSigma : ∀ x, sigma (algebraMap F L x) = algebraMap F L (tau x))
    (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n (LinearCoefficientAutomorphismsR3.specialLinear tau g)).val =
      coefficients sigma (specialEquiv F L n g).val := by
  apply Units.ext
  ext i j
  exact (hSigma (g i j)).symm

theorem specialEquiv_graph_coefficients (tau : F ≃+* F) (sigma : L ≃+* L)
    (hSigma : ∀ x, sigma (algebraMap F L x) = algebraMap F L (tau x))
    (g : SpecialLinearGroup (Fin n) F) :
    (specialEquiv F L n (StandardLinearAutomorphismsR3.graph F (Fin n)
      (LinearCoefficientAutomorphismsR3.specialLinear tau g))).val =
      inverseTranspose (coefficients sigma (specialEquiv F L n g).val) := by
  rw [specialEquiv_graph, specialEquiv_coefficients F L n tau sigma hSigma]

end Feit.StandardLinearFixedActionsR6
