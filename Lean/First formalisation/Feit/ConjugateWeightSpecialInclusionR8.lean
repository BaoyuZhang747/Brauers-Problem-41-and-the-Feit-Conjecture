import Feit.ConjugateWeightSpecialBaseChangeR7
import Feit.SpecialLinearSplitBaseChangeR7
import Feit.MatrixSubalgebraSpecialAmbientSchemeR7
import Feit.SpecialLinearAmbientCoordinateR6
import Feit.ScalarExtensionPullbackNaturalityR7

/-! The literal lower SL inclusion commutes with scalar extension and the
same conjugating matrix. This square follows from actual matrix coordinates
on every algebra, not from a supplied inclusion-comparison premise. -/
noncomputable section
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateWeightSpecialInclusionR8
private theorem special_coordinate_ext (K I : Type) [CommRing K]
    [Fintype I] [DecidableEq I] (w : I → ℤ)
    {A : Type} [CommRing A] [Algebra K A]
    (f g : SpecialLinearCentralizerCoordinateR6.SpecialRing K I w →ₐ[K] A)
    (hfg : SpecialLinearCentralizerCoordinateR6.toSpecial K I w f=
      SpecialLinearCentralizerCoordinateR6.toSpecial K I w g) : f=g :=
  (SpecialLinearCentralizerCoordinateR6.coordinateEquiv K I w).injective hfg

open Matrix ConjugateWeightRationalAlgebraR7 ConjugateWeightBaseChangeR7
open MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3 FiniteFieldFixedMatricesR3

variable (F L I : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  [Algebra.IsAlgebraic F L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I L)
  (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
  (hh : coefficients (qFrobeniusEquiv F L) h=h*permutationUnit L e)
  (hDescent : AlgebraicClosureMatrixSubspaceDescentStatementR7.Statement F L I)
local notation "B₀" => rationalAlgebra L I w h F
local notation "R₀" => ConjugateWeightSpecialPointsR7.RationalRing F L I w h
local notation "R" => ConjugateWeightSpecialPointsR7.BaseRing F L I w h
local notation "S" => SpecialLinearCentralizerCoordinateR6.SpecialRing L I w
local notation "Rtop" => SpecialLinearSplitPointsR7.RationalRing I F
local notation "j" => MatrixSubalgebraSpecialAmbientCoordinateR7.ambientPullback F I B₀
local notation "EL" => ConjugateWeightSpecialBaseChangeR7.equiv F L I w h e he hh hDescent
local notation "EA" => SpecialLinearSplitBaseChangeR7.equiv I I F L (Equiv.refl I) h
local notation "jL" => SpecialLinearAmbientCoordinateR6.ambientPullback L I w

variable (A : Type) [CommRing A] [Algebra L A] [Algebra F A] [IsScalarTower F L A]

theorem lower_homEquiv_points (f : R →ₐ[L] A) :
    SpecialLinearCentralizerCoordinateR6.toSpecial L I w
      (ConjugateWeightSpecialPointsR7.homEquiv F L I w h e he hh hDescent A f)=
    ConjugateWeightSpecialPointsR7.conjugateEquiv F L I w h e he hh hDescent A
      (MatrixSubalgebraSpecialCoordinateR7.toSpecial F I B₀
        (ConjugateWeightSpecialPointsR7.restrict F L I w h A f)) :=
  SpecialLinearCentralizerCoordinateR6.toSpecial_fromSpecial L I w _

theorem point_inclusion (g : MatrixSubalgebraSpecialFunctorR7.specialPoints F I B₀ A) :
    SpecialLinearSplitPointsR7.pointEquiv I I L (Equiv.refl I) h A
      ((SpecialLinearWeightProperR6.zeroEquiv I A).symm g.val)=
    SpecialLinearWeightProperR6.forgetWeights I w A
      (ConjugateWeightSpecialPointsR7.conjugateEquiv F L I w h e he hh hDescent A g) := by
  apply Subtype.ext
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearSplitPointsR7.pointEquiv_toGL]
  change Units.mapEquiv (Matrix.reindexRingEquiv A (Equiv.refl I).symm).toMulEquiv
    ((baseMatrix I A L h)⁻¹ * SpecialLinearGroup.toGL g.val * baseMatrix I A L h)=
      SpecialLinearGroup.toGL (ConjugateWeightSpecialPointsR7.conjugateEquiv F L I w h e he hh hDescent A g).val
  rw [ConjugateWeightSpecialPointsR7.conjugateEquiv_toGL]
  apply Units.ext
  rfl

theorem restrict_tensor (f : R →ₐ[L] A) :
    SpecialLinearSplitPointsR7.restrict I F L A
      (f.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j))=
    (ConjugateWeightSpecialPointsR7.restrict F L I w h A f).comp j := by
  ext x
  change f (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j (1 ⊗ₜ[F] x))=f (1 ⊗ₜ[F] j x)
  rw [ScalarExtensionPullbackNaturalityR7.tensorMap_right]

theorem coordinate_square :
    (EL).toAlgHom.comp (ScalarExtensionPullbackNaturalityR7.tensorMap F L Rtop R₀ j)=
      (jL).comp (EA).toAlgHom := by
  apply (SpecialLinearSplitPointsR7.homEquiv I I F L (Equiv.refl I) h S).injective
  rw [SpecialLinearSplitBaseChangeR7.homEquiv_precompose]
  apply special_coordinate_ext L I (fun _=>0) (A := S)
  rw [SpecialLinearSplitPointsR7.homEquiv_points,restrict_tensor,
    MatrixSubalgebraSpecialAmbientCoordinateR7.toSpecial_ambientPullback,
    point_inclusion F L I w h e he hh hDescent S]
  rw [←show (AlgHom.id L S).comp jL=jL from rfl,
    SpecialLinearAmbientCoordinateR6.toSpecial_ambientPullback]
  have hp := congrArg (SpecialLinearCentralizerCoordinateR6.toSpecial L I w (A := S))
    (ConjugateWeightSpecialBaseChangeR7.homEquiv_equiv F L I w h e he hh hDescent)
  rw [lower_homEquiv_points F L I w h e he hh hDescent S] at hp
  exact congrArg (SpecialLinearWeightProperR6.forgetWeights I w S) hp

end Feit.ConjugateWeightSpecialInclusionR8
