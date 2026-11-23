import Feit.GeneralLinearDiagonalCentralizerR12
import Feit.GeneralLinearInnerSchemeR7
import Feit.GeneralLinearDiagonalWordSquareR12

/-! Conjugation by an actual point of the weighted GL centralizer gives
another represented closed full-diagonal embedding into that SAME group.
Its ambient composite, scalar square and every-algebra matrix formula are
proved from the universal conjugated matrix. No torus recognition input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearConjugateDiagonalR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearDiagonalHopfR6
open GeneralLinearDiagonalSchemeR6 GeneralLinearCentralizerSchemeR6
open GeneralLinearInnerSchemeR7

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C : GeneralLinearGroup I K)
  (hC : C ∈ GeneralLinearWeightCentralizerR6.centralizer I w K)

def universalConjugate : GeneralLinearWeightCentralizerR6.centralizer I w
    (CoordinateAlgebra K I) :=
  let c := GeneralLinearWeightCentralizerR6.map I w
    (algebraMap K (CoordinateAlgebra K I)) ⟨C, hC⟩
  c * GeneralLinearDiagonalCentralizerR12.universalDiagonal K I w * c⁻¹

def overEmbedding : (diagonalGroup K I).X ⟶ (centralizerGroup K I w).X :=
  (pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I))).symm
    (universalConjugate K I w C hC)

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
    overEmbedding K I w C hC ≫ (inclusion K I w).hom.hom =
      (diagonalEmbedding K I).hom.hom ≫ (schemeIso K I C).hom.hom.hom := by
  apply (GeneralLinearAffineGroupR6.pointEquiv K I
    (CommAlgCat.of K (CoordinateAlgebra K I))).injective
  rw [inclusion_point, schemeIso_point_formula, diagonal_point]
  change ((pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I)))
    ((pointEquiv K I w (CommAlgCat.of K (CoordinateAlgebra K I))).symm
      (universalConjugate K I w C hC))).val = _
  rw [MulEquiv.apply_symm_apply]
  rfl

instance overEmbedding_isMonHom : IsMonHom (overEmbedding K I w C hC) := by
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion K I w
  letI : Mono (inclusion K I w).hom.hom :=
    Over.mono_of_mono_left (inclusion K I w).hom.hom
  constructor
  · apply (cancel_mono (inclusion K I w).hom.hom).mp
    rw [Category.assoc, overEmbedding_fac, IsMonHom.one_hom, IsMonHom.one_hom]
  · apply (cancel_mono (inclusion K I w).hom.hom).mp
    rw [Category.assoc, overEmbedding_fac]
    rw [IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      ← Category.assoc, tensorHom_comp_tensorHom, overEmbedding_fac]

def embedding : diagonalGroup K I ⟶ centralizerGroup K I w :=
  Grp.homMk (overEmbedding K I w C hC)

theorem embedding_fac :
    embedding K I w C hC ≫ inclusion K I w =
      diagonalEmbedding K I ≫ (schemeIso K I C).hom := by
  apply Grp.hom_ext
  exact overEmbedding_fac K I w C hC

theorem embedding_isClosedImmersion :
    IsClosedImmersion (embedding K I w C hC).hom.hom.left := by
  letI := GeneralLinearCentralizerClosedR6.inclusion_isClosedImmersion K I w
  letI := GeneralLinearDiagonalClosedImmersionR12.diagonalEmbedding_isClosedImmersion K I
  letI : IsClosedImmersion
      ((overEmbedding K I w C hC).left ≫ (inclusion K I w).hom.hom.left) := by
    change IsClosedImmersion
      ((overEmbedding K I w C hC ≫ (inclusion K I w).hom.hom).left)
    rw [overEmbedding_fac]
    change IsClosedImmersion ((diagonalEmbedding K I).hom.hom.left ≫
      (schemeIso K I C).hom.hom.hom.left)
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion
    (overEmbedding K I w C hC).left (inclusion K I w).hom.hom.left

theorem scalar_fixed :
    generalLinearCocharacter K I (fun _ => 1) ≫ (schemeIso K I C).hom =
      generalLinearCocharacter K I (fun _ => 1) := by
  apply Grp.hom_ext
  apply (GeneralLinearAffineGroupR6.pointEquiv K I
    (CommAlgCat.of K (LaurentPolynomial K))).injective
  change GeneralLinearAffineGroupR6.pointEquiv K I _
    ((generalLinearCocharacter K I (fun _ => 1)).hom.hom ≫
      (schemeIso K I C).hom.hom.hom) = _
  rw [schemeIso_point_formula, generalLinearCocharacter_point]
  have hc : baseMatrix K I C (LaurentPolynomial K) *
      IntegerWeightCocharacterLaurentR3.coordinates K (fun _ : I => 1) =
      IntegerWeightCocharacterLaurentR3.coordinates K (fun _ : I => 1) *
        baseMatrix K I C (LaurentPolynomial K) := by
    apply Units.ext
    funext i j
    simp only [Units.val_mul, IntegerWeightCocharacterLaurentR3.coordinates_matrix,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    exact mul_comm ((baseMatrix K I C (LaurentPolynomial K)).val i j)
      (LaurentPolynomial.T (1 : ℤ))
  rw [hc, mul_assoc, mul_inv_cancel, mul_one]

theorem scalar_square :
    cocharacter K I (fun _ => 1) ≫ embedding K I w C hC ≫ inclusion K I w =
      generalLinearCocharacter K I (fun _ => 1) := by
  rw [embedding_fac, ← Category.assoc, ← generalLinearCocharacter_eq_comp,
    scalar_fixed]

theorem embedding_point (A : CommAlgCat.{0} K)
    (x : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (diagonalGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A
      (x ≫ (embedding K I w C hC).hom.hom ≫ (inclusion K I w).hom.hom) =
      baseMatrix K I C A * ClassicalConcreteTorusBaseChangeR8.diagonalUnit A I
        (GeneralLinearDiagonalWordR12.pointCoordinates K I A x) *
          (baseMatrix K I C A)⁻¹ := by
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (x ≫ overEmbedding K I w C hC ≫ (inclusion K I w).hom.hom) = _
  rw [overEmbedding_fac, ← Category.assoc, schemeIso_point_formula,
    GeneralLinearDiagonalWordSquareR12.diagonal_point]

end Feit.GeneralLinearConjugateDiagonalR12
