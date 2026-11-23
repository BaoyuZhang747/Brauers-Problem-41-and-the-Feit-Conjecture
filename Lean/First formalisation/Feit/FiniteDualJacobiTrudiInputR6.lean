import Feit.FiniteNewtonElementaryR6
import Feit.FiniteJacobiTrudiR3

/-! The integral dual Jacobi--Trudi identity, Macdonald second edition,
I.3 (3.5), printed41, is kept as one explicit published proposition.
The elementary determinant uses exactly the rows of the actual Young diagram,
with degree-zero value one and negative-index value zero (I.2, printed21).
Its minimal square size is the height of that diagram, independently of the
number of alphabet variables.  No inhabitant of the proposition is asserted.

Renaming the alphabet and mapping integer coefficients are proved below.
The signed Newton consequence uses the separately proved Newton-to-elementary
identity.  No Green, character, theta, eta, or multiplicity conclusion is part
of the published input. -/

noncomputable section
namespace Feit.FiniteDualJacobiTrudiInputR6
open MvPolynomial FiniteJacobiTrudiR3 FiniteNewtonDeterminantR3

variable (σ : Type*) [Fintype σ] (R : Type*) [CommRing R]

/-- Signed elementary entries at the minimal permitted matrix size. -/
def elementaryMatrix (μ : YoungDiagram) :
    Matrix (Fin (μ.colLen 0)) (Fin (μ.colLen 0)) (MvPolynomial σ R) :=
  fun i j =>
    if 0 ≤ (μ.rowLen i.val : ℤ) - i.val + j.val then
      esymm σ R ((μ.rowLen i.val : ℤ) - i.val + j.val).toNat else 0

/-- Literal elementary determinant at the minimal permitted matrix size. -/
def elementaryDeterminant (μ : YoungDiagram) : MvPolynomial σ R :=
  Matrix.det (elementaryMatrix σ R μ)

variable {S : Type*} [CommRing S]

theorem map_elementaryDeterminant (f : R →+* S) (μ : YoungDiagram) :
    MvPolynomial.map f (elementaryDeterminant σ R μ) =
      elementaryDeterminant σ S μ := by
  classical
  unfold elementaryDeterminant
  rw [RingHom.map_det]
  congr 1
  funext i j
  change MvPolynomial.map f (if _ then _ else _) = if _ then _ else _
  split_ifs
  · exact map_esymm σ R _ f
  · exact map_zero _

variable {τ : Type*} [Fintype τ]

theorem rename_elementaryDeterminant (e : σ ≃ τ) (μ : YoungDiagram) :
    MvPolynomial.rename e (elementaryDeterminant σ R μ) =
      elementaryDeterminant τ R μ := by
  classical
  unfold elementaryDeterminant
  rw [AlgHom.map_det]
  congr 1
  funext i j
  change MvPolynomial.rename e (if _ then _ else _) = if _ then _ else _
  split_ifs
  · exact rename_esymm σ R _ e
  · exact map_zero _

/-- Macdonald I.3 (3.5), specialized to integer polynomials in any finite
standard alphabet and to the minimal determinant size.  This is a proposition,
not a postulated theorem or an inhabited instance. -/
def DualJacobiTrudiInput : Prop :=
  ∀ (n : ℕ) (μ : YoungDiagram),
    elementaryDeterminant (Fin n) ℤ μ = schur (Fin n) ℤ μ.transpose

variable [DecidableEq σ] (hdual : DualJacobiTrudiInput)

include hdual in
theorem integer_dual_jacobiTrudi (μ : YoungDiagram) :
    elementaryDeterminant σ ℤ μ = schur σ ℤ μ.transpose := by
  classical
  have h := congrArg (MvPolynomial.rename (Fintype.equivFin σ).symm)
    (hdual (Fintype.card σ) μ)
  simpa only [rename_elementaryDeterminant, rename_schur] using h

include hdual in
theorem dual_jacobiTrudi (μ : YoungDiagram) :
    elementaryDeterminant σ R μ = schur σ R μ.transpose := by
  classical
  have h := congrArg (MvPolynomial.map (Int.castRingHom R))
    (integer_dual_jacobiTrudi σ hdual μ)
  simpa only [map_elementaryDeterminant, map_schur] using h

variable [Algebra ℚ R]

include hdual in
theorem signedNewton_eq_schur_transpose (μ : YoungDiagram) :
    diagramExpression (fun r => (-1 : R) ^ (r - 1) • psum σ R r) μ =
      schur σ R μ.transpose := by
  classical
  rw [FiniteNewtonElementaryR6.diagramExpression_signed_psum]
  exact dual_jacobiTrudi σ R hdual μ

include hdual in
theorem signedNewton_transpose_eq_schur (μ : YoungDiagram) :
    diagramExpression (fun r => (-1 : R) ^ (r - 1) • psum σ R r) μ.transpose =
      schur σ R μ := by
  classical
  simpa only [YoungDiagram.transpose_transpose] using
    signedNewton_eq_schur_transpose σ R hdual μ.transpose

end Feit.FiniteDualJacobiTrudiInputR6
