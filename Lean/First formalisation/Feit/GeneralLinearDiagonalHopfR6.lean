import Feit.GeneralLinearRepresentableHopfR6
import Feit.IntegerWeightHopfCoordinatesR6

/-! Exact generic-matrix Hopf formulas and the diagonal torus map. The
bialgebra compatibility is derived on the actual matrix coordinates. -/

noncomputable section
open scoped BigOperators TensorProduct CategoryTheory.MonObj
open CategoryTheory Bialgebra
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalHopfR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearRepresentableHopfR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]

theorem counit_eq : counitAlgHom K (CoordinateRing K I)=
    fromMatrix K I (1 : Matrix.GeneralLinearGroup I K) := rfl

theorem comul_eq : comulAlgHom K (CoordinateRing K I)=
    fromMatrix K I
      (toMatrix K I (Algebra.TensorProduct.includeLeft :
        CoordinateRing K I →ₐ[K] CoordinateRing K I ⊗[K] CoordinateRing K I) *
       toMatrix K I (Algebra.TensorProduct.includeRight :
        CoordinateRing K I →ₐ[K] CoordinateRing K I ⊗[K] CoordinateRing K I)) := rfl

theorem counit_entry (i j : I) :
    counitAlgHom K (CoordinateRing K I) (entry K I i j)=(1:Matrix I I K) i j := by
  rw [counit_eq,fromMatrix_entry]
  rfl

set_option maxHeartbeats 800000 in
theorem comul_entry (i j : I) :
    comulAlgHom K (CoordinateRing K I) (entry K I i j)=
      ∑ k,entry K I i k ⊗ₜ[K] entry K I k j := by
  rw [comul_eq,fromMatrix_entry]
  change ∑ k, toMatrix K I (Algebra.TensorProduct.includeLeft :
    CoordinateRing K I →ₐ[K] CoordinateRing K I ⊗[K] CoordinateRing K I) i k *
    toMatrix K I (Algebra.TensorProduct.includeRight :
    CoordinateRing K I →ₐ[K] CoordinateRing K I ⊗[K] CoordinateRing K I) k j = _
  simp only [toMatrix_apply,Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply,Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]

theorem coordinate_algHom_ext {A : Type u} [CommRing A] [Algebra K A]
    {f g : CoordinateRing K I →ₐ[K] A} (h : ∀ i j,f (entry K I i j)=g (entry K I i j)) :
    f=g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (Matrix.det (genericMatrix K I)))
  apply MvPolynomial.algHom_ext
  intro ij
  exact h ij.1 ij.2

end Feit.GeneralLinearDiagonalHopfR6

namespace Feit.GeneralLinearDiagonalHopfR6
open GeneralLinearCoordinateAlgebraR6 GeneralLinearRepresentableHopfR6
open IntegerWeightHopfCoordinatesR6
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

def diagonalPullback : CoordinateRing K I →ₐ[K] CoordinateAlgebra K I :=
  fromMatrix K I (diagonalCoordinates K I)

theorem diagonalPullback_entry (i j : I) :
    diagonalPullback K I (entry K I i j)=if i=j then coordinate K I i else 0 := by
  rw [diagonalPullback,fromMatrix_entry]
  simp [diagonalCoordinates,Matrix.diagonal_apply]

omit [Fintype I] in
theorem coordinate_counit (i : I) :
    counitAlgHom K (CoordinateAlgebra K I) (coordinate K I i)=1 :=
  (AddMonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K)
    (basisExponent I i)).counit_eq_one

omit [Fintype I] in
theorem coordinate_comul (i : I) :
    comulAlgHom K (CoordinateAlgebra K I) (coordinate K I i)=
      coordinate K I i ⊗ₜ[K] coordinate K I i :=
  (AddMonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K)
    (basisExponent I i)).comul_eq_tmul_self

theorem diagonalPullback_counit :
    (counitAlgHom K (CoordinateAlgebra K I)).comp (diagonalPullback K I)=
      counitAlgHom K (CoordinateRing K I) := by
  apply coordinate_algHom_ext K I
  intro i j
  simp only [AlgHom.comp_apply,diagonalPullback_entry,counit_entry]
  by_cases hij:i=j
  · subst j
    simp
    exact coordinate_counit K I i
  · simp [hij]

theorem diagonalPullback_comul :
    (Algebra.TensorProduct.map (diagonalPullback K I) (diagonalPullback K I)).comp
      (comulAlgHom K (CoordinateRing K I))=
        (comulAlgHom K (CoordinateAlgebra K I)).comp (diagonalPullback K I) := by
  apply coordinate_algHom_ext K I
  intro i j
  simp only [AlgHom.comp_apply,comul_entry,map_sum,Algebra.TensorProduct.map_tmul,
    diagonalPullback_entry]
  by_cases hij:i=j
  · subst j
    simp [TensorProduct.ite_tmul]
    exact (coordinate_comul K I i).symm
  · simp [TensorProduct.ite_tmul,hij]

/-- The actual diagonal embedding is contravariantly a bialgebra morphism. -/
def diagonalBialgHom : CoordinateRing K I →ₐc[K] CoordinateAlgebra K I :=
  .ofAlgHom (diagonalPullback K I) (diagonalPullback_counit K I)
    (diagonalPullback_comul K I)

theorem diagonalBialgHom_entry (i j : I) :
    diagonalBialgHom K I (entry K I i j)=if i=j then coordinate K I i else 0 :=
  diagonalPullback_entry K I i j

end Feit.GeneralLinearDiagonalHopfR6
