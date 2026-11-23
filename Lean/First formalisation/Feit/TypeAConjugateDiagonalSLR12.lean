import Feit.TypeADiagonalSLClosedImmersionR12
import Feit.SpecialLinearConjugateAmbientSchemeR8

/-! The actual diagonal torus, embedded into ambient SL through the same
represented weight centralizer and an arbitrary specified base-field
conjugator. The scheme map is a closed immersion and its points over every
base algebra are exactly C * diagonal(t) * C^-1. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAConjugateDiagonalSLR12
open TypeADiagonalTorusRepresentationR8 TypeADiagonalSLMapR8
open TypeADiagonalSLClosedImmersionR12 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientSchemeR6 GeneralLinearInnerSchemeR7
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : GeneralLinearGroup I K)

def conjugatedDiagonal : TypeADiagonalFrobeniusR8.specialTorus K I ⟶
    specialGroup K I (fun _ => 0) :=
  diagonalScheme K I w ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C

theorem conjugatedDiagonal_hom : (conjugatedDiagonal K I w C).hom.hom =
    (diagonalScheme K I w).hom.hom ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom := rfl

theorem conjugatedDiagonal_isClosedImmersion :
    IsClosedImmersion (conjugatedDiagonal K I w C).hom.hom.left := by
  letI := diagonalScheme_isClosedImmersion I K w
  letI := SpecialLinearConjugateAmbientSchemeR8.inclusion_isClosedImmersion K I w C
  change IsClosedImmersion ((diagonalScheme K I w).hom.hom.left ≫
    (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C).hom.hom.left)
  infer_instance

theorem diagonalScheme_point (A : CommAlgCat.{u} K)
    (f : SpecialCoordinateRing I K →ₐ[K] A) :
    (pointEquiv K I w A ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op ≫
      (diagonalScheme K I w).hom.hom)).val =
      TypeABlockMatrixRootsR8.diagonal I A (specialCoordinatePoints I K A f) := by
  have hd : (diagonalScheme K I w).hom.hom =
      (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom (diagonalPullback K I w)).op := rfl
  rw [pointEquiv_apply, hd]
  unfold SpecialLinearCentralizerSchemeR6.coordinatePullback
  simp only [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact diagonalPullback_points K I w A f

theorem conjugatedDiagonal_point_toGL (A : CommAlgCat.{u} K)
    (f : SpecialCoordinateRing I K →ₐ[K] A) :
    SpecialLinearGroup.toGL (ambientPointEquiv K I A
      ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op ≫
        (conjugatedDiagonal K I w C).hom.hom)) =
      baseMatrix K I C A * SpecialLinearGroup.toGL
        (TypeABlockMatrixRootsR8.diagonal I A (specialCoordinatePoints I K A f)) *
          (baseMatrix K I C A)⁻¹ := by
  rw [conjugatedDiagonal_hom, ← Category.assoc,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point_toGL, diagonalScheme_point]

end Feit.TypeAConjugateDiagonalSLR12
