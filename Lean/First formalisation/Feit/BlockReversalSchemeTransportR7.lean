import Feit.BlockReversalMatrixTransportR7
import Feit.GeneralLinearInnerSchemeR7

/-! The reversal transport is an actual automorphism of the represented
GL group scheme. The original permutation matrix and every algebra-valued
block inclusion agree with its formula; finite points are not used to
infer an algebraic morphism. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.BlockReversalSchemeTransportR7
open MatrixPermutationConjugationR3 WeightCentralizerSemilinearR6
open BlockReversalMatrixTransportR7 GeneralLinearWeightCentralizerR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

theorem permutation_map (A : Type u) [CommRing A] (f : K →+* A)
    (r : Equiv.Perm I) :
    GeneralLinearGroup.map f (permutationUnit K r)=permutationUnit A r := by
  apply Units.ext
  ext i j
  change f ((permutationUnit K r).val i j)=(permutationUnit A r).val i j
  rw [permutationUnit_apply,permutationUnit_apply]
  split_ifs <;> simp

def schemeIso (r : Equiv.Perm I) :
    GeneralLinearAffineGroupR6.generalLinearGroup K I ≅
      GeneralLinearAffineGroupR6.generalLinearGroup K I :=
  GeneralLinearInnerSchemeR7.schemeIso K I (permutationUnit K r)

theorem schemeIso_point (r : Equiv.Perm I) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (schemeIso K I r).hom.hom.hom)=
      reindex I A r (GeneralLinearAffineGroupR6.pointEquiv K I A f) := by
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (f ≫ (GeneralLinearInnerSchemeR7.schemeIso K I (permutationUnit K r)).hom.hom.hom)=_
  rw [GeneralLinearInnerSchemeR7.schemeIso_point_formula,reindex_conjugation]
  unfold GeneralLinearInnerSchemeR7.baseMatrix
  rw [permutation_map]

theorem schemeIso_block_iff (w : I → ℤ) (r : Equiv.Perm I)
    (hw : ∀i j,w (r i)=w (r j) ↔ w i=w j) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (schemeIso K I r).hom.hom.hom)
      ∈centralizer I w A ↔
    GeneralLinearAffineGroupR6.pointEquiv K I A f∈centralizer I w A := by
  rw [schemeIso_point]
  exact reindex_mem I w A r hw _

theorem schemeIso_determinant (r : Equiv.Perm I) (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (GeneralLinearAffineGroupR6.generalLinearGroup K I).X) :
    GeneralLinearGroup.det
      (GeneralLinearAffineGroupR6.pointEquiv K I A (f ≫ (schemeIso K I r).hom.hom.hom))=
    GeneralLinearGroup.det (GeneralLinearAffineGroupR6.pointEquiv K I A f) := by
  rw [schemeIso_point,reindex_determinant]

end Feit.BlockReversalSchemeTransportR7
