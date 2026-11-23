import Feit.GeneralLinearDiagonalWordR12

/-! The literal matrices of arbitrary full diagonal-torus points, before
and after the represented signed-permutation word. Both formulas hold on
every commutative base algebra, without a field-point density argument. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalWordPointsR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearDiagonalWordR12 GeneralLinearDiagonalSchemeR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearDiagonalHopfR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

theorem diagonalEmbedding_point (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    (GeneralLinearAffineGroupR6.pointEquiv K I A
      (x ≫ (diagonalEmbedding K I).hom.hom)).val =
        Matrix.diagonal (fun i => (pointCoordinates K I A x i : A)) := by
  ext i j
  rw [GeneralLinearAffineGroupR6.pointEquiv_entry]
  unfold GeneralLinearAffineGroupR6.coordinatePullback
  change (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
    (x ≫ (algSpec (CommRingCat.of K)).map
      (CommAlgCat.ofHom (diagonalPullback K I)).op)).unop.hom) (entry K I i j) = _
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  change (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage x).unop.hom)
    (diagonalPullback K I (entry K I i j)) = _
  rw [diagonalPullback_entry]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Matrix.diagonal_apply_eq]
    exact (coordinates_value K I A _ i).symm
  · simp only [hij, if_false, map_zero, Matrix.diagonal_apply_ne _ hij]

theorem word_diagonalEmbedding_point (e : Equiv.Perm I) (Q : ℤ)
    (A : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    (GeneralLinearAffineGroupR6.pointEquiv K I A
      (x ≫ (word K I e Q).hom.hom ≫ (diagonalEmbedding K I).hom.hom)).val =
        Matrix.diagonal (fun i => ((pointCoordinates K I A x (e.symm i) ^ Q : Aˣ) : A)) := by
  rw [← Category.assoc, diagonalEmbedding_point]
  congr 1
  funext i
  rw [word_point]

end Feit.GeneralLinearDiagonalWordPointsR12
