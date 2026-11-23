import Feit.IntegerWeightHopfCoordinatesR6
import Feit.ImportedAlgebraicGeometryGroupAffineR6

/-! Genuine Spec group morphism for the checked Hopf coordinate pullback.
Its actual scheme-coordinate map recovers the literal Laurent matrix and
determinant. No algebraic GL/PGL or Levi identification is asserted. -/

noncomputable section
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
namespace Feit.IntegerWeightSchemeCocharacterR6
open IntegerWeightHopfCoordinatesR6

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

abbrev multiplicativeGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (LaurentPolynomial K)))

abbrev diagonalGroup : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj
    (Opposite.op (CommHopfAlgCat.of K (CoordinateAlgebra K I)))

def cocharacter (w : I → ℤ) : multiplicativeGroup K ⟶ diagonalGroup K I :=
  (hopfSpec (CommRingCat.of K)).map
    (Quiver.Hom.op (CommHopfAlgCat.ofHom (pullback K I w)))

theorem cocharacter_underlying (w : I → ℤ) :
    (cocharacter K I w).hom.hom.left=
      Spec.map (CommRingCat.ofHom (pullback K I w).toAlgHom.toRingHom) := rfl

/-- Recover the coordinate map from the actual scheme morphism via the
fully faithful affine Spec functor. -/
def coordinatePullback (w : I → ℤ) : CoordinateAlgebra K I →+* LaurentPolynomial K :=
  (Spec.preimage (cocharacter K I w).hom.hom.left).hom

theorem coordinatePullback_eq (w : I → ℤ) :
    coordinatePullback K I w=(pullback K I w).toAlgHom.toRingHom := by
  unfold coordinatePullback
  rw [cocharacter_underlying,Spec.preimage_map]
  rfl

theorem coordinatePullback_basis (w : I → ℤ) (i : I) :
    coordinatePullback K I w (coordinate K I i)=LaurentPolynomial.T (w i) := by
  rw [coordinatePullback_eq]
  exact pullback_coordinate K I w i

theorem coordinatePullback_determinant (w : I → ℤ) (hw : ∑ i,w i=0) :
    coordinatePullback K I w
      (AddMonoidAlgebra.single (fun _ : I => (1:ℤ)) 1)=1 := by
  rw [coordinatePullback_eq]
  exact pullback_determinant_eq_one K I w hw

theorem coordinatePullback_matrix (w : I → ℤ) :
    Units.map (coordinatePullback K I w).mapMatrix.toMonoidHom
      (diagonalCoordinates K I)=IntegerWeightCocharacterLaurentR3.coordinates K w := by
  rw [coordinatePullback_eq]
  exact map_diagonalCoordinates K I w

theorem cocharacter_injective : Function.Injective (cocharacter K I) := by
  intro w v h
  have hh : coordinatePullback K I w=coordinatePullback K I v := by
    unfold coordinatePullback
    rw [h]
  funext i
  have he := congrArg (fun f : CoordinateAlgebra K I →+* LaurentPolynomial K =>
    f (coordinate K I i)) hh
  rw [coordinatePullback_basis,coordinatePullback_basis] at he
  have hd := congrArg LaurentPolynomial.degree he
  simpa only [LaurentPolynomial.degree_T,WithBot.coe_inj] using hd

end Feit.IntegerWeightSchemeCocharacterR6
