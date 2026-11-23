import Feit.GeneralLinearDiagonalClosedImmersionR12
import Feit.GeneralLinearCentralizerClosedR6

/-! The actual full diagonal torus embeds in every weighted GL centralizer.
The map is constructed from its universal diagonal matrix, and its composite
with the literal centralizer inclusion is the actual GL diagonal embedding.
Closedness and the whole scalar-cocharacter square are derived from that
composite. No projective quotient or maximality assertion is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalCentralizerR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearDiagonalHopfR6
open GeneralLinearDiagonalSchemeR6 GeneralLinearCentralizerSchemeR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def universalDiagonal : GeneralLinearWeightCentralizerR6.centralizer I w
    (CoordinateAlgebra K I) :=
  ⟨diagonalCoordinates K I, by
    apply (GeneralLinearWeightCentralizerR6.mem_centralizer I w _ _).mpr
    intro i j hij
    have hne : i ≠ j := fun h => hij (congrArg w h)
    change Matrix.diagonal (coordinate K I) i j = 0
    exact Matrix.diagonal_apply_ne _ hne⟩

def overEmbedding : (diagonalGroup K I).X ⟶ (centralizerGroup K I w).X :=
  (pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I))).symm
    (universalDiagonal K I w)

private theorem diagonal_point :
    GeneralLinearAffineGroupR6.pointEquiv K I
      (CommAlgCat.of K (CoordinateAlgebra K I)) (diagonalEmbedding K I).hom.hom =
        diagonalCoordinates K I := by
  rw [GeneralLinearAffineGroupR6.pointEquiv_apply]
  change toMatrix K I
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      ((algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom (diagonalPullback K I)).op)).unop.hom) = _
  rw [Functor.FullyFaithful.preimage_map]
  exact toMatrix_fromMatrix K I _

theorem overEmbedding_fac :
    overEmbedding K I w ≫ (inclusion K I w).hom.hom =
      (diagonalEmbedding K I).hom.hom := by
  apply (GeneralLinearAffineGroupR6.pointEquiv K I
    (CommAlgCat.of K (CoordinateAlgebra K I))).injective
  rw [inclusion_point, diagonal_point]
  change ((pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I)))
    ((pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I))).symm
      (universalDiagonal K I w))).val = diagonalCoordinates K I
  rw [MulEquiv.apply_symm_apply]
  rfl

instance overEmbedding_isMonHom : IsMonHom (overEmbedding K I w) := by
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion K I w
  letI : Mono (inclusion K I w).hom.hom :=
    Over.mono_of_mono_left (inclusion K I w).hom.hom
  constructor
  · apply (cancel_mono (inclusion K I w).hom.hom).mp
    rw [Category.assoc, overEmbedding_fac, IsMonHom.one_hom, IsMonHom.one_hom]
  · apply (cancel_mono (inclusion K I w).hom.hom).mp
    rw [Category.assoc, overEmbedding_fac, IsMonHom.mul_hom,
      Category.assoc, IsMonHom.mul_hom, ← Category.assoc, tensorHom_comp_tensorHom,
      overEmbedding_fac]

def embedding : diagonalGroup K I ⟶ centralizerGroup K I w :=
  Grp.homMk (overEmbedding K I w)

theorem embedding_fac : embedding K I w ≫ inclusion K I w = diagonalEmbedding K I := by
  apply Grp.hom_ext
  exact overEmbedding_fac K I w

theorem embedding_isClosedImmersion :
    IsClosedImmersion (embedding K I w).hom.hom.left := by
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion K I w
  letI : IsClosedImmersion
      ((overEmbedding K I w).left ≫ (inclusion K I w).hom.hom.left) := by
    change IsClosedImmersion ((overEmbedding K I w ≫ (inclusion K I w).hom.hom).left)
    rw [overEmbedding_fac]
    exact GeneralLinearDiagonalClosedImmersionR12.diagonalEmbedding_isClosedImmersion K I
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (overEmbedding K I w).left (inclusion K I w).hom.hom.left

theorem scalar_square :
    cocharacter K I (fun _ => 1) ≫ embedding K I w ≫ inclusion K I w =
      generalLinearCocharacter K I (fun _ => 1) := by
  rw [embedding_fac]
  exact (generalLinearCocharacter_eq_comp K I (fun _ => 1)).symm

end Feit.GeneralLinearDiagonalCentralizerR12
