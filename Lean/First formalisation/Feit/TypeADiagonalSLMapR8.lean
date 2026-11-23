import Feit.TypeADiagonalFrobeniusR8
import Feit.TypeABlockMatrixRootsR8
import Feit.SpecialLinearCentralizerSchemeR6

/-! The genuine diagonal torus morphism into the SAME represented SL block
centralizer. Its Hopf compatibility is checked on actual matrix coordinates,
and its all-algebra points are the literal determinant-one diagonal matrices.
No maximality, density or abstract torus-recognition premise is supplied. -/
noncomputable section
open scoped BigOperators Classical TensorProduct
open CategoryTheory AlgebraicGeometry Bialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.TypeADiagonalSLMapR8
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
open SpecialLinearCentralizerCoordinateR6 SpecialLinearCentralizerHopfR6
open GeneralLinearCentralizerCoordinateR6
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I→ℤ)

local notation "R" => SpecialCoordinateRing I K

def universalTuple : DiagonalSL I Rˣ :=
  specialCoordinatePoints I K R (AlgHom.id K R)

theorem universalTuple_entry (i : I) :
    ((universalTuple K I).val i:R)=AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 := by
  have h := special_coordinate_value I K R (AlgHom.id K R) (Pi.single i 1)
  have hp : (∏j,(universalTuple K I).val j^(Pi.single i 1 : I→ℤ) j)=
      (universalTuple K I).val i := by simp [Pi.single_apply]
  change AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1=
    (((∏j,(universalTuple K I).val j^(Pi.single i 1 : I→ℤ) j):Rˣ):R) at h
  rw [hp] at h
  exact h.symm

def diagonalPullback : SpecialRing K I w→ₐ[K]R :=
  fromSpecial K I w
    ⟨TypeABlockMatrixRootsR8.diagonal I R (universalTuple K I),
      TypeABlockMatrixRootsR8.diagonal_mem I R w (universalTuple K I)⟩

theorem diagonalPullback_entry (i j : I) :
    diagonalPullback K I w (specialQuotient K I w (quotientMap K I w
      (GeneralLinearCoordinateAlgebraR6.entry K I i j)))=
      Matrix.diagonal (fun k=>AddMonoidAlgebra.single (classOf I (Pi.single k 1)) 1 : I→R) i j := by
  rw [diagonalPullback,fromSpecial_entry]
  change Matrix.diagonal (fun k=>((universalTuple K I).val k:R)) i j=_
  simp only [universalTuple_entry]

theorem diagonalPullback_counit :
    (counitAlgHom K R).comp (diagonalPullback K I w)=counitAlgHom K (SpecialRing K I w) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I (A := K)
  intro i j
  change counitAlgHom K R
    (diagonalPullback K I w (specialQuotient K I w (quotientMap K I w
      (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    counitAlgHom K (SpecialRing K I w)
      (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j)))
  rw [diagonalPullback_entry,SpecialLinearCentralizerHopfR6.counit_eq,fromSpecial_entry]
  change counitAlgHom K R
    (Matrix.diagonal (fun k=>AddMonoidAlgebra.single (classOf I (Pi.single k 1)) 1 : I→R) i j)=
      (1:Matrix I I K) i j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    exact (show IsGroupLikeElem K
      (AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 : R) from
        AddMonoidAlgebra.isGroupLikeElem_single_one _).counit_eq_one
  · simp [Matrix.diagonal_apply,hij]

theorem diagonalPullback_comul :
    (Algebra.TensorProduct.map (diagonalPullback K I w) (diagonalPullback K I w)).comp
      (comulAlgHom K (SpecialRing K I w))=
        (comulAlgHom K R).comp (diagonalPullback K I w) := by
  apply Ideal.Quotient.algHom_ext
  apply Ideal.Quotient.algHom_ext
  apply GeneralLinearDiagonalHopfR6.coordinate_algHom_ext K I (A := R⊗[K]R)
  intro i j
  change Algebra.TensorProduct.map (diagonalPullback K I w) (diagonalPullback K I w)
    (comulAlgHom K (SpecialRing K I w)
      (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=
    comulAlgHom K R (diagonalPullback K I w
      (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j))))
  rw [diagonalPullback_entry,SpecialLinearCentralizerHopfR6.comul_entry]
  simp only [map_sum,Algebra.TensorProduct.map_tmul,diagonalPullback_entry]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply,TensorProduct.ite_tmul,TensorProduct.zero_tmul,
      TensorProduct.tmul_ite,TensorProduct.tmul_zero]
    simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
    exact (show IsGroupLikeElem K
      (AddMonoidAlgebra.single (classOf I (Pi.single i 1)) 1 : R) from
        AddMonoidAlgebra.isGroupLikeElem_single_one _).comul_eq_tmul_self.symm
  · simp [Matrix.diagonal_apply,TensorProduct.ite_tmul,TensorProduct.tmul_ite,hij]

def diagonalBialgHom : SpecialRing K I w→ₐc[K]R :=
  .ofAlgHom (diagonalPullback K I w) (diagonalPullback_counit K I w)
    (diagonalPullback_comul K I w)

def diagonalScheme : TypeADiagonalFrobeniusR8.specialTorus K I⟶
    SpecialLinearCentralizerSchemeR6.specialGroup K I w :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (diagonalBialgHom K I w)))

theorem diagonalScheme_underlying : (diagonalScheme K I w).hom.hom.left=
    Spec.map (CommRingCat.ofHom (diagonalPullback K I w).toRingHom) := rfl

variable (A : Type u) [CommRing A] [Algebra K A]

theorem diagonalPullback_points (f : R→ₐ[K]A) :
    (toSpecial K I w (f.comp (diagonalPullback K I w))).val=
      TypeABlockMatrixRootsR8.diagonal I A (specialCoordinatePoints I K A f) := by
  apply Subtype.ext
  ext i j
  rw [toSpecial_entry]
  change f (diagonalPullback K I w
    (specialQuotient K I w (quotientMap K I w (GeneralLinearCoordinateAlgebraR6.entry K I i j))))=_
  rw [diagonalPullback_entry]
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,TypeABlockMatrixRootsR8.diagonal_val]
    have h := special_coordinate_value I K A f (Pi.single i 1)
    simpa [Pi.single_apply] using h
  · simp [TypeABlockMatrixRootsR8.diagonal,hij]

end Feit.TypeADiagonalSLMapR8
