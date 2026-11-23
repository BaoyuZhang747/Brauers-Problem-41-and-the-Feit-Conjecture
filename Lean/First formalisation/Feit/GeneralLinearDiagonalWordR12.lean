import Feit.TypeADiagonalFrobeniusR8
import Feit.GeneralLinearDiagonalSchemeR6

/-! The signed permutation on the full diagonal torus is a genuine HopfSpec
morphism on the full lattice Z^I. Its points over every base algebra have
the literal formula t_i ↦ t_(e^-1 i)^Q. Using e^-1 as the parameter gives
the opposite word t_i ↦ t_(e i)^Q. No projective quotient or inverse
Frobenius scheme morphism is used. -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalWordR12
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open TypeADiagonalTorusRepresentationR8

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]
  (e : Equiv.Perm I) (Q : ℤ)

def pullback : CoordinateAlgebra K I →ₐc[K] CoordinateAlgebra K I :=
  AddMonoidAlgebra.mapDomainBialgHom K
    (TypeADiagonalFrobeniusR8.coordinatePullback I e Q)

theorem pullback_monomial (a : I → ℤ) :
    pullback K I e Q (AddMonoidAlgebra.single a 1) =
      AddMonoidAlgebra.single (TypeADiagonalFrobeniusR8.coordinatePullback I e Q a) 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ a 1

theorem pullback_coordinate (i : I) :
    pullback K I e Q (coordinate K I i) =
      AddMonoidAlgebra.single (Q • basisExponent I (e.symm i)) 1 := by
  rw [coordinate, pullback_monomial]
  congr 1
  ext j
  by_cases h : j = e.symm i
  · subst j
    simp [TypeADiagonalFrobeniusR8.coordinatePullback, basisExponent]
  · have he : i ≠ e j := by
      intro he
      apply h
      apply e.injective
      simpa using he.symm
    simp [TypeADiagonalFrobeniusR8.coordinatePullback, basisExponent,
      Pi.single_apply, h, Ne.symm h, he]

def word : diagonalGroup K I ⟶ diagonalGroup K I :=
  (hopfSpec (CommRingCat.of K)).map
    (CommHopfAlgCat.ofHom (pullback K I e Q)).op

theorem word_underlying : (word K I e Q).hom.hom.left =
    Spec.map (CommRingCat.ofHom (pullback K I e Q).toAlgHom.toRingHom) := rfl

variable (A : Type u) [CommRing A] [Algebra K A]

def coordinates (f : CoordinateAlgebra K I →ₐ[K] A) (i : I) : Aˣ :=
  Additive.toMul (groupAlgebraPoints K A (I → ℤ) f (basisExponent I i))

theorem coordinates_value (f : CoordinateAlgebra K I →ₐ[K] A) (i : I) :
    (coordinates K I A f i : A) = f (coordinate K I i) := rfl

theorem monomial_zsmul_value (f : CoordinateAlgebra K I →ₐ[K] A)
    (a : I → ℤ) (q : ℤ) :
    f (AddMonoidAlgebra.single (q • a) 1) =
      ((Additive.toMul (groupAlgebraPoints K A (I → ℤ) f a) ^ q : Aˣ) : A) := by
  have h := (groupAlgebraPoints K A (I → ℤ) f).map_zsmul q a
  exact congrArg (fun x : Additive Aˣ => ((Additive.toMul x : Aˣ) : A)) h

theorem coordinates_pullback (f : CoordinateAlgebra K I →ₐ[K] A) (i : I) :
    coordinates K I A (f.comp (pullback K I e Q).toAlgHom) i =
      coordinates K I A f (e.symm i) ^ Q := by
  apply Units.ext
  rw [coordinates_value]
  change f (pullback K I e Q (coordinate K I i)) = _
  rw [pullback_coordinate]
  exact monomial_zsmul_value K I A f (basisExponent I (e.symm i)) Q

def pointCoordinates (B : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op B) ⟶ (diagonalGroup K I).X) : I → Bˣ :=
  coordinates K I B (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage x).unop.hom)

theorem word_point (B : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op B) ⟶ (diagonalGroup K I).X)
    (i : I) :
    pointCoordinates K I B (x ≫ (word K I e Q).hom.hom) i =
      pointCoordinates K I B x (e.symm i) ^ Q := by
  unfold pointCoordinates
  change coordinates K I B
    (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (x ≫ (algSpec (CommRingCat.of K)).map
        (CommAlgCat.ofHom (pullback K I e Q).toAlgHom).op)).unop.hom) i = _
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact coordinates_pullback K I e Q B _ i

end Feit.GeneralLinearDiagonalWordR12
