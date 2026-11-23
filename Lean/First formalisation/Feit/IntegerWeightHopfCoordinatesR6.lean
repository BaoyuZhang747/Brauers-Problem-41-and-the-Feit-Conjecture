import Feit.IntegerWeightCocharacterLaurentR3
import Feit.ImportedRingTheoryHopfAlgebraMonoidAlgebraR6

/-! The integer-weight coordinate pullback is a genuine bialgebra morphism
between the actual Hopf algebras of the diagonal torus and the multiplicative
group. Its universal diagonal matrix is exactly the existing Laurent matrix.
This does not yet construct algebraic GL/PGL or identify an algebraic Levi. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.IntegerWeightHopfCoordinatesR6

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]

abbrev CoordinateAlgebra := AddMonoidAlgebra K (I → ℤ)

def basisExponent (i : I) : I → ℤ := Pi.single i 1

def coordinate (i : I) : CoordinateAlgebra K I :=
  AddMonoidAlgebra.single (basisExponent I i) 1

def inverseCoordinate (i : I) : CoordinateAlgebra K I :=
  AddMonoidAlgebra.single (-basisExponent I i) 1

def diagonalCoordinates : (Matrix I I (CoordinateAlgebra K I))ˣ where
  val := Matrix.diagonal (coordinate K I)
  inv := Matrix.diagonal (inverseCoordinate K I)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [coordinate,inverseCoordinate,AddMonoidAlgebra.single_mul_single,
      add_neg_cancel,mul_one,← AddMonoidAlgebra.one_def,Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [coordinate,inverseCoordinate,AddMonoidAlgebra.single_mul_single,
      neg_add_cancel,mul_one,← AddMonoidAlgebra.one_def,Matrix.diagonal_one]

def weightMap (w : I → ℤ) : (I → ℤ) →+ ℤ where
  toFun m := ∑ i, m i * w i
  map_zero' := by simp
  map_add' m n := by simp [add_mul,Finset.sum_add_distrib]

theorem weightMap_basis (w : I → ℤ) (i : I) :
    weightMap I w (basisExponent I i)=w i := by
  simp [weightMap,basisExponent,Pi.single_apply]

theorem weightMap_determinant (w : I → ℤ) :
    weightMap I w (fun _ => 1)=∑ i,w i := by
  simp [weightMap]

/-- This preserves both multiplication and comultiplication of the actual
group-coordinate Hopf algebras, not merely their underlying rings. -/
def pullback (w : I → ℤ) : CoordinateAlgebra K I →ₐc[K] LaurentPolynomial K :=
  AddMonoidAlgebra.mapDomainBialgHom K (weightMap I w)

theorem pullback_monomial (w : I → ℤ) (m : I → ℤ) :
    pullback K I w (AddMonoidAlgebra.single m 1)=
      LaurentPolynomial.T (∑ i,m i*w i) := by
  change AddMonoidAlgebra.mapDomainBialgHom K (weightMap I w)
    (AddMonoidAlgebra.single m 1)=_
  rw [AddMonoidAlgebra.mapDomainBialgHom_single]
  rfl

theorem pullback_coordinate (w : I → ℤ) (i : I) :
    pullback K I w (coordinate K I i)=LaurentPolynomial.T (w i) := by
  change AddMonoidAlgebra.mapDomainBialgHom K (weightMap I w)
    (AddMonoidAlgebra.single (basisExponent I i) 1)=_
  rw [AddMonoidAlgebra.mapDomainBialgHom_single,weightMap_basis]
  rfl

theorem pullback_determinant (w : I → ℤ) :
    pullback K I w (AddMonoidAlgebra.single (fun _ : I => (1:ℤ)) 1)=
      LaurentPolynomial.T (∑ i,w i) := by
  rw [pullback_monomial]
  simp

theorem pullback_determinant_eq_one (w : I → ℤ) (hw : ∑ i,w i=0) :
    pullback K I w (AddMonoidAlgebra.single (fun _ : I => (1:ℤ)) 1)=1 := by
  rw [pullback_determinant,hw,LaurentPolynomial.T_zero]

theorem map_diagonalCoordinates (w : I → ℤ) :
    Units.map ((pullback K I w).toAlgHom.toRingHom.mapMatrix).toMonoidHom
      (diagonalCoordinates K I)=IntegerWeightCocharacterLaurentR3.coordinates K w := by
  apply Units.ext
  ext i j
  by_cases hij : i=j
  · subst j
    simp [diagonalCoordinates,IntegerWeightCocharacterLaurentR3.coordinates,
      pullback_coordinate]
  · simp [diagonalCoordinates,IntegerWeightCocharacterLaurentR3.coordinates,hij]

theorem evaluate_coordinate (w : I → ℤ) (t : Kˣ) (i : I) :
    LaurentPolynomial.eval₂ (RingHom.id K) t (pullback K I w (coordinate K I i))=
      ((t^(w i):Kˣ):K) := by
  rw [pullback_coordinate,LaurentPolynomial.eval₂_T]

theorem evaluate_diagonalCoordinates (w : I → ℤ) (t : Kˣ) :
    IntegerWeightCocharacterLaurentR3.evaluation K t
      (Units.map ((pullback K I w).toAlgHom.toRingHom.mapMatrix).toMonoidHom
        (diagonalCoordinates K I))=IntegerWeightCocharacterR3.cocharacter K w t := by
  rw [map_diagonalCoordinates,IntegerWeightCocharacterLaurentR3.evaluation_coordinates]

end Feit.IntegerWeightHopfCoordinatesR6
