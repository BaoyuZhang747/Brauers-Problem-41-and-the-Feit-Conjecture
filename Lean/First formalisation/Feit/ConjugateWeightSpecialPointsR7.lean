import Feit.ConjugateWeightCoordinatePointsR7
import Feit.MatrixSubalgebraSpecialCoordinateR7
import Feit.SpecialLinearCentralizerCoordinateR6

/-! The SAME-h all-algebra point comparison restricted to actual determinant
one. The source and target are literal subgroups of SL. Conjugation preserves
the determinant by the actual matrix identity, not a kernel-comparison premise. -/

noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightSpecialPointsR7
open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

universe u v z
variable (F L I : Type u) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)

abbrev RationalRing := MatrixSubalgebraSpecialCoordinateR7.SpecialRing F I (rationalAlgebra L I w h F)
instance rationalCommRing : CommRing (RationalRing F L I w h) :=
  inferInstanceAs (CommRing (MatrixSubalgebraSpecialCoordinateR7.SpecialRing F I
    (rationalAlgebra L I w h F)))

abbrev BaseRing := L ⊗[F] RationalRing F L I w h

instance baseCommRing : CommRing (BaseRing F L I w h) :=
  inferInstanceAs (CommRing (L ⊗[F] RationalRing F L I w h))

variable (A : Type v) [CommRing A] [Algebra F A] [Algebra L A] [IsScalarTower F L A]

def restrict (f : BaseRing F L I w h →ₐ[L] A) : RationalRing F L I w h →ₐ[F] A :=
  (AlgHom.liftEquiv F L (RationalRing F L I w h) A).symm f

theorem restrict_apply (f : BaseRing F L I w h →ₐ[L] A) (x : RationalRing F L I w h) :
    restrict F L I w h A f x=f (1 ⊗ₜ[F] x) := rfl

def conjugateEquiv : MatrixSubalgebraSpecialFunctorR7.specialPoints F I (rationalAlgebra L I w h F) A ≃
    SpecialLinearWeightBlocksR6.specialCentralizer I w A where
  toFun g :=
    let c := ConjugateWeightCoordinatePointsR7.conjugateEquiv F L I w h e he hh hDescent A
      (MatrixSubalgebraSpecialFunctorR7.inclusion F I (rationalAlgebra L I w h F) A g)
    ⟨⟨c.val.val,by
        change Matrix.det ((baseMatrix I A L h).inv*g.val.val*(baseMatrix I A L h).val)=1
        exact (Matrix.det_units_conj (baseMatrix I A L h)⁻¹ g.val.val).trans g.val.property⟩,by
      change SpecialLinearGroup.toGL _∈GeneralLinearWeightCentralizerR6.centralizer I w A
      have hc : SpecialLinearGroup.toGL (⟨c.val.val,by
          change Matrix.det ((baseMatrix I A L h).inv*g.val.val*(baseMatrix I A L h).val)=1
          exact (Matrix.det_units_conj (baseMatrix I A L h)⁻¹ g.val.val).trans g.val.property⟩:
          SpecialLinearGroup I A)=c.val := Units.ext rfl
      rw [hc]
      exact c.property⟩
  invFun g :=
    let c := (ConjugateWeightCoordinatePointsR7.conjugateEquiv F L I w h e he hh hDescent A).symm
      (GeneralLinearCentralizerDeterminantR6.specialInclusion I w A g)
    ⟨⟨c.val.val,by
        change Matrix.det ((baseMatrix I A L h).val*g.val.val*(baseMatrix I A L h).inv)=1
        exact (Matrix.det_units_conj (baseMatrix I A L h) g.val.val).trans g.val.property⟩,by
      change SpecialLinearGroup.toGL _∈MatrixSubalgebraUnitFunctorR7.points F A I (rationalAlgebra L I w h F)
      have hc : SpecialLinearGroup.toGL (⟨c.val.val,by
          change Matrix.det ((baseMatrix I A L h).val*g.val.val*(baseMatrix I A L h).inv)=1
          exact (Matrix.det_units_conj (baseMatrix I A L h) g.val.val).trans g.val.property⟩:
          SpecialLinearGroup I A)=c.val := Units.ext rfl
      rw [hc]
      exact c.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    change (baseMatrix I A L h).val*((baseMatrix I A L h).inv*g.val.val*
      (baseMatrix I A L h).val)*(baseMatrix I A L h).inv=g.val.val
    simp only [←mul_assoc,(baseMatrix I A L h).val_inv,one_mul]
    rw [mul_assoc,(baseMatrix I A L h).val_inv,mul_one]
  right_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    change (baseMatrix I A L h).inv*((baseMatrix I A L h).val*g.val.val*
      (baseMatrix I A L h).inv)*(baseMatrix I A L h).val=g.val.val
    simp only [←mul_assoc,(baseMatrix I A L h).inv_val,one_mul]
    rw [mul_assoc,(baseMatrix I A L h).inv_val,mul_one]

theorem conjugateEquiv_toGL (g : MatrixSubalgebraSpecialFunctorR7.specialPoints F I
    (rationalAlgebra L I w h F) A) :
    SpecialLinearGroup.toGL (conjugateEquiv F L I w h e he hh hDescent A g).val=
      (baseMatrix I A L h)⁻¹*SpecialLinearGroup.toGL g.val*(baseMatrix I A L h) := Units.ext rfl

def homEquiv : (BaseRing F L I w h →ₐ[L] A) ≃
    (SpecialLinearCentralizerCoordinateR6.SpecialRing L I w →ₐ[L] A) :=
  (((AlgHom.liftEquiv F L (RationalRing F L I w h) A).symm.trans
    (MatrixSubalgebraSpecialCoordinateR7.coordinateEquiv F I (rationalAlgebra L I w h F))).trans
    (conjugateEquiv F L I w h e he hh hDescent A)).trans
    (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L I w).symm

theorem homEquiv_matrix (f : BaseRing F L I w h →ₐ[L] A) :
    SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L I w
      (homEquiv F L I w h e he hh hDescent A f)).val=
      (baseMatrix I A L h)⁻¹*SpecialLinearGroup.toGL
        (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I (rationalAlgebra L I w h F)
          (restrict F L I w h A f)).val*(baseMatrix I A L h) := by
  change SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L I w
    (SpecialLinearCentralizerCoordinateR6.fromSpecial L I w _)).val=_
  rw [SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial]
  exact conjugateEquiv_toGL F L I w h e he hh hDescent A _

variable (C : Type z) [CommRing C] [Algebra F C] [Algebra L C] [IsScalarTower F L C]

theorem restrict_comp (f : BaseRing F L I w h →ₐ[L] A) (g : A →ₐ[L] C) :
    restrict F L I w h C (g.comp f)=(g.restrictScalars F).comp (restrict F L I w h A f) := by
  apply AlgHom.ext
  intro x
  rfl

theorem homEquiv_naturality (f : BaseRing F L I w h →ₐ[L] A) (g : A →ₐ[L] C) :
    homEquiv F L I w h e he hh hDescent C (g.comp f)=
      g.comp (homEquiv F L I w h e he hh hDescent A f) := by
  apply (SpecialLinearCentralizerCoordinateR6.coordinateEquiv L I w).injective
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L I w _).val=
    SpecialLinearGroup.toGL (SpecialLinearCentralizerCoordinateR6.toSpecial L I w _).val
  rw [SpecialLinearCentralizerCoordinateR6.toSpecial_comp]
  have hmap (x : SpecialLinearWeightBlocksR6.specialCentralizer I w A) :
      SpecialLinearGroup.toGL (SpecialLinearWeightBlocksR6.specialMap I w g.toRingHom x).val=
        GeneralLinearGroup.map g.toRingHom (SpecialLinearGroup.toGL x.val) := Units.ext rfl
  rw [hmap,homEquiv_matrix,homEquiv_matrix,restrict_comp,MatrixSubalgebraSpecialCoordinateR7.toSpecial_comp]
  have hmapSource (x : MatrixSubalgebraSpecialFunctorR7.specialPoints F I
      (rationalAlgebra L I w h F) A) :
      SpecialLinearGroup.toGL (MatrixSubalgebraSpecialFunctorR7.map F I
        (rationalAlgebra L I w h F) A C (g.restrictScalars F) x).val=
          GeneralLinearGroup.map g.toRingHom (SpecialLinearGroup.toGL x.val) := Units.ext rfl
  rw [hmapSource,map_mul,map_mul,map_inv,ConjugateWeightCoordinatePointsR7.baseMatrix_map]

end Feit.ConjugateWeightSpecialPointsR7
