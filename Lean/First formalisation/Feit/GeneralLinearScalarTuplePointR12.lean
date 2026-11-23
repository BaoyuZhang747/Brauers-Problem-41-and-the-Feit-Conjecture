import Feit.GeneralLinearDiagonalTuplePointR12

/-! The actual whole-scalar cocharacter sends a scalar point to the
literal constant unit tuple. Thus a scalar-compatible represented torus
embedding has exactly the scalar matrix law on every base algebra. -/
noncomputable section
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearScalarTuplePointR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearDiagonalSchemeR6 GeneralLinearDiagonalWordR12
open GeneralLinearDiagonalTuplePointR12 TypeADiagonalTorusRepresentationR8

variable (K I : Type) [Field K] [Fintype I] [DecidableEq I]
variable (A : CommAlgCat.{0} K)

def unitLatticePoint (c : Aˣ) : ℤ →+ Additive Aˣ where
  toFun z := Additive.ofMul (c ^ z)
  map_zero' := by simp
  map_add' z w := by exact zpow_add c z w

def unitPoint (c : Aˣ) :
    (algSpec (CommRingCat.of K)).obj (op A) ⟶ (multiplicativeGroup K).X :=
  (algSpec (CommRingCat.of K)).map
    (CommAlgCat.ofHom ((groupAlgebraPoints K A ℤ).symm (unitLatticePoint K A c))).op

theorem cocharacter_coordinates (w : I → ℤ) (c : Aˣ) :
    pointCoordinates K I A (unitPoint K A c ≫ (cocharacter K I w).hom.hom) =
      fun i => c ^ w i := by
  funext i
  unfold pointCoordinates unitPoint
  change coordinates K I A
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      ((algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom ((groupAlgebraPoints K A ℤ).symm
          (unitLatticePoint K A c))).op ≫
        (algSpec (CommRingCat.of K)).map
          (CommAlgCat.ofHom (IntegerWeightHopfCoordinatesR6.pullback K I w).toAlgHom).op)).unop.hom) i = _
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map,
    Functor.FullyFaithful.preimage_map]
  apply Units.ext
  change (groupAlgebraPoints K A ℤ).symm (unitLatticePoint K A c)
    (IntegerWeightHopfCoordinatesR6.pullback K I w (coordinate K I i)) = ((c ^ w i : Aˣ) : A)
  rw [IntegerWeightHopfCoordinatesR6.pullback_coordinate]
  exact congrArg (fun f : ℤ →+ Additive Aˣ => ((Additive.toMul (f (w i)) : Aˣ) : A))
    ((groupAlgebraPoints K A ℤ).apply_symm_apply (unitLatticePoint K A c))

theorem tuplePoint_commonScalar (c : Aˣ) :
    tuplePoint K I A (commonScalar I Aˣ c) =
      unitPoint K A c ≫ (cocharacter K I (fun _ => 1)).hom.hom := by
  apply diagonal_point_injective K I A
  dsimp only
  rw [tuplePoint_diagonal, GeneralLinearDiagonalWordSquareR12.diagonal_point,
    cocharacter_coordinates]
  simp only [zpow_one]
  rfl

def tupleHom (f : diagonalGroup K I ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I) :
    (I → Aˣ) →* Matrix.GeneralLinearGroup I A where
  toFun t := GeneralLinearAffineGroupR6.pointEquiv K I A
    (tuplePoint K I A t ≫ f.hom.hom)
  map_one' := by
    change GeneralLinearAffineGroupR6.pointEquiv K I A
      (tuplePointHom K I A 1 ≫ f.hom.hom) = 1
    rw [map_one, MonObj.one_comp, map_one]
  map_mul' t u := by
    change GeneralLinearAffineGroupR6.pointEquiv K I A
      (tuplePointHom K I A (t * u) ≫ f.hom.hom) = _
    rw [map_mul, MonObj.mul_comp, map_mul]
    rfl

theorem tupleHom_injective
    (f : diagonalGroup K I ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I)
    [Mono f.hom.hom] : Function.Injective (tupleHom K I A f) := by
  intro t u h
  apply tuplePoint_injective K I A
  exact (cancel_mono f.hom.hom).mp
    ((GeneralLinearAffineGroupR6.pointEquiv K I A).injective h)

theorem tupleHom_scalar
    (f : diagonalGroup K I ⟶ GeneralLinearAffineGroupR6.generalLinearGroup K I)
    (hscalar : cocharacter K I (fun _ => 1) ≫ f =
      generalLinearCocharacter K I (fun _ => 1)) (c : Aˣ) :
    tupleHom K I A f (commonScalar I Aˣ c) = Matrix.GeneralLinearGroup.scalar I c := by
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (tuplePoint K I A (commonScalar I Aˣ c) ≫ f.hom.hom) = _
  rw [tuplePoint_commonScalar, Category.assoc]
  have hs := congrArg (fun g : multiplicativeGroup K ⟶
    GeneralLinearAffineGroupR6.generalLinearGroup K I => g.hom.hom) hscalar
  change (cocharacter K I (fun _ => 1)).hom.hom ≫ f.hom.hom =
    (generalLinearCocharacter K I (fun _ => 1)).hom.hom at hs
  rw [hs, generalLinearCocharacter_eq_comp]
  change GeneralLinearAffineGroupR6.pointEquiv K I A
    (unitPoint K A c ≫ (cocharacter K I (fun _ => 1)).hom.hom ≫
      (diagonalEmbedding K I).hom.hom) = _
  rw [← Category.assoc, GeneralLinearDiagonalWordSquareR12.diagonal_point,
    cocharacter_coordinates]
  apply Units.ext
  simp only [zpow_one]
  rfl

end Feit.GeneralLinearScalarTuplePointR12
