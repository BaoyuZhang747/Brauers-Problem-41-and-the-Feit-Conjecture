import Feit.TypeAConjugateDiagonalSLR12
import Feit.SpecialLinearLeviNormalizerR8

/-! A specified centralizer element conjugates the actual diagonal torus
inside the same represented lower SL group. Its ambient inclusion is the
previously constructed conjugate diagonal, with the same all-algebra values.
No maximality or geometric-torus coverage is assumed. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeALowerConjugateDiagonalSLR12
open TypeADiagonalTorusRepresentationR8 TypeADiagonalSLMapR8
open TypeADiagonalSLClosedImmersionR12 TypeAConjugateDiagonalSLR12
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearInnerGraphSchemeR8 GeneralLinearInnerSchemeR7

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : GeneralLinearGroup I K)
  (hC : C ∈ GeneralLinearWeightCentralizerR6.centralizer I w K)

def lowerAut : Aut (specialGroup K I w) :=
  SpecialLinearLeviInnerR8.lowerInner K I w 1 C
    (by simpa only [inv_one, one_mul, mul_one] using hC)

theorem lowerAut_square :
    ambientInclusion K I w ≫ (innerAut K I C).hom =
      (lowerAut K I w C hC).hom ≫ ambientInclusion K I w := by
  have h := SpecialLinearLeviInnerR8.lowerInner_square K I w 1 C
    (by simpa only [inv_one, one_mul, mul_one] using hC)
  simpa only [lowerAut, SpecialLinearLeviNormalizerR8.inclusion_one] using h

def lowerDiagonal : TypeADiagonalFrobeniusR8.specialTorus K I ⟶
    specialGroup K I w :=
  diagonalScheme K I w ≫ (lowerAut K I w C hC).hom

theorem lowerDiagonal_isClosedImmersion :
    IsClosedImmersion (lowerDiagonal K I w C hC).hom.hom.left := by
  letI := diagonalScheme_isClosedImmersion I K w
  change IsClosedImmersion ((diagonalScheme K I w).hom.hom.left ≫
    (lowerAut K I w C hC).hom.hom.hom.left)
  infer_instance

theorem lowerDiagonal_inclusion :
    lowerDiagonal K I w C hC ≫ ambientInclusion K I w =
      conjugatedDiagonal K I w C := by
  calc
    _ = diagonalScheme K I w ≫
        ((lowerAut K I w C hC).hom ≫ ambientInclusion K I w) :=
      Category.assoc _ _ _
    _ = diagonalScheme K I w ≫
        (ambientInclusion K I w ≫ (innerAut K I C).hom) := by
      rw [← lowerAut_square]
    _ = _ := rfl

theorem lowerDiagonal_point_toGL (A : CommAlgCat.{u} K)
    (f : SpecialCoordinateRing I K →ₐ[K] A) :
    SpecialLinearGroup.toGL (pointEquiv K I w A
      ((algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op ≫
        (lowerDiagonal K I w C hC).hom.hom)).val =
      baseMatrix K I C A * SpecialLinearGroup.toGL
        (TypeABlockMatrixRootsR8.diagonal I A (specialCoordinatePoints I K A f)) *
          (baseMatrix K I C A)⁻¹ := by
  have hp := congrArg (fun k : TypeADiagonalFrobeniusR8.specialTorus K I ⟶
      specialGroup K I (fun _ => 0) =>
        (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op ≫ k.hom.hom)
    (lowerDiagonal_inclusion K I w C hC)
  simp only [Grp.comp_hom_hom, ← Category.assoc] at hp
  have hv := congrArg (fun k => SpecialLinearGroup.toGL (ambientPointEquiv K I A k)) hp
  rw [ambientPointEquiv_inclusion, conjugatedDiagonal_point_toGL] at hv
  exact hv

end Feit.TypeALowerConjugateDiagonalSLR12
