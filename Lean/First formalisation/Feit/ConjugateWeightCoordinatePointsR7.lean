import Feit.ConjugateWeightDescentPointsR7
import Feit.MatrixSubalgebraUnitCoordinateR7
import Feit.GeneralLinearCentralizerCoordinateR6

/-! The genuine natural algebra-map equivalence for the base-changed rational
unit coordinate algebra and the standard weight-centralizer coordinate algebra.
The point comparison is the literal SAME-h conjugation on every test algebra. -/

noncomputable section
open scoped TensorProduct
namespace Feit.ConjugateWeightCoordinatePointsR7
open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

universe u v z
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

abbrev RationalRing := MatrixSubalgebraUnitCoordinateR7.UnitRing F I (rationalAlgebra L I w h F)
abbrev BaseRing := L ⊗[F] RationalRing F L I w h

variable (A : Type v) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

def restrict (f : BaseRing F L I w h →ₐ[L] A) : RationalRing F L I w h →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing F L I w h) A).symm f

theorem restrict_apply (f : BaseRing F L I w h →ₐ[L] A) (x : RationalRing F L I w h) :
    restrict F L I w h A f x=f (1 ⊗ₜ[F] x) := rfl

def conjugateEquiv : MatrixSubalgebraUnitFunctorR7.points F A I (rationalAlgebra L I w h F) ≃
    GeneralLinearWeightCentralizerR6.centralizer I w A where
  toFun g := ⟨(baseMatrix I A L h)⁻¹*g.val*(baseMatrix I A L h),by
    have hg := g.property
    have heq := ConjugateWeightDescentPointsR7.unit_points_eq F L I w h e he hh hDescent A
    have hc : g.val∈ConjugateWeightDescentPointsR7.centralizer L I w h A := by
      simpa only [←heq] using hg
    exact hc⟩
  invFun g := ⟨(baseMatrix I A L h)*g.val*(baseMatrix I A L h)⁻¹,by
    rw [ConjugateWeightDescentPointsR7.unit_points_eq F L I w h e he hh hDescent A,
      ConjugateWeightDescentPointsR7.mem_centralizer]
    simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using g.property⟩
  left_inv g := by
    apply Subtype.ext
    change (baseMatrix I A L h)*((baseMatrix I A L h)⁻¹*g.val*(baseMatrix I A L h))*
      (baseMatrix I A L h)⁻¹=g.val
    simp only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
  right_inv g := by
    apply Subtype.ext
    change (baseMatrix I A L h)⁻¹*((baseMatrix I A L h)*g.val*(baseMatrix I A L h)⁻¹)*
      (baseMatrix I A L h)=g.val
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

def homEquiv : (BaseRing F L I w h →ₐ[L] A) ≃
    (GeneralLinearCentralizerCoordinateR6.CentralizerRing L I w →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing F L I w h) A).symm.trans
    (MatrixSubalgebraUnitCoordinateR7.coordinateEquiv F I (rationalAlgebra L I w h F))).trans
    (conjugateEquiv F L I w h e he hh hDescent A)).trans
    (GeneralLinearCentralizerCoordinateR6.coordinateEquiv L I w).symm

theorem homEquiv_matrix (f : BaseRing F L I w h →ₐ[L] A) :
    (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w
      (homEquiv F L I w h e he hh hDescent A f)).val=
      (baseMatrix I A L h)⁻¹*
        (MatrixSubalgebraUnitCoordinateR7.toPoints F I (rationalAlgebra L I w h F)
          (restrict F L I w h A f)).val*(baseMatrix I A L h) := by
  change (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w
    (GeneralLinearCentralizerCoordinateR6.fromCentralizer L I w _)).val=_
  rw [GeneralLinearCentralizerCoordinateR6.toCentralizer_fromCentralizer]
  rfl

variable (C : Type z) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

theorem restrict_comp (f : BaseRing F L I w h →ₐ[L] A) (g : A →ₐ[L] C) :
    restrict F L I w h C (g.comp f)=(g.restrictScalars F).comp (restrict F L I w h A f) := by
  apply AlgHom.ext
  intro x
  rfl

theorem baseMatrix_map (g : A →ₐ[L] C) :
    GeneralLinearGroup.map g.toRingHom (baseMatrix I A L h)=baseMatrix I C L h := by
  apply Units.ext
  ext i j
  exact g.commutes (h.val i j)

theorem homEquiv_naturality (f : BaseRing F L I w h →ₐ[L] A) (g : A →ₐ[L] C) :
    homEquiv F L I w h e he hh hDescent C (g.comp f)=
      g.comp (homEquiv F L I w h e he hh hDescent A f) := by
  apply (GeneralLinearCentralizerCoordinateR6.coordinateEquiv L I w).injective
  apply Subtype.ext
  change (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w _).val=
    (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w _).val
  rw [GeneralLinearCentralizerCoordinateR6.toCentralizer_comp]
  change (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w _).val=
    GeneralLinearGroup.map g.toRingHom (GeneralLinearCentralizerCoordinateR6.toCentralizer L I w _).val
  rw [homEquiv_matrix,homEquiv_matrix,restrict_comp,MatrixSubalgebraUnitCoordinateR7.toPoints_comp]
  change (baseMatrix I C L h)⁻¹*GeneralLinearGroup.map g.toRingHom
      (MatrixSubalgebraUnitCoordinateR7.toPoints F I (rationalAlgebra L I w h F)
        (restrict F L I w h A f)).val*(baseMatrix I C L h)=_
  rw [map_mul,map_mul,map_inv,baseMatrix_map]

end Feit.ConjugateWeightCoordinatePointsR7
