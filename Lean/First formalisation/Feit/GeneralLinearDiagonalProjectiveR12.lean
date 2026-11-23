import Feit.GeneralLinearDiagonalWordR12

/-! The actual full diagonal torus maps to the already represented projective
diagonal torus by the sum-zero character inclusion. The opposite signed word
commutes with this map as a morphism of group schemes. Its every-algebra
point map is the literal common-scalar quotient of the same unit tuple.
This does not assert an ambient PGL representation or a quotient recognition
theorem for an arbitrary geometric torus. -/
noncomputable section
open scoped BigOperators Classical
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
namespace Feit.GeneralLinearDiagonalProjectiveR12
open TypeADiagonalLatticesR8 TypeADiagonalTorusRepresentationR8
open IntegerWeightHopfCoordinatesR6 IntegerWeightSchemeCocharacterR6
open GeneralLinearDiagonalWordR12

universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I]

def quotientPullback : ProjectiveCoordinateRing I K →ₐc[K] CoordinateAlgebra K I :=
  AddMonoidAlgebra.mapDomainBialgHom K (total I).ker.subtype

theorem quotientPullback_monomial (y : Cocharacter I) :
    quotientPullback K I (AddMonoidAlgebra.single y 1) =
      AddMonoidAlgebra.single y.val 1 :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ y 1

def projection : diagonalGroup K I ⟶ TypeADiagonalFrobeniusR8.projectiveTorus K I :=
  (hopfSpec (CommRingCat.of K)).map
    (CommHopfAlgCat.ofHom (quotientPullback K I)).op

theorem coordinate_square (e : Equiv.Perm I) (Q : ℤ) :
    (GeneralLinearDiagonalWordR12.pullback K I e.symm Q).comp (quotientPullback K I) =
      (quotientPullback K I).comp (TypeADiagonalFrobeniusR8.projectivePullback K I e Q) := by
  ext y : 1
  · change GeneralLinearDiagonalWordR12.pullback K I e.symm Q
      (quotientPullback K I (AddMonoidAlgebra.single y 1)) =
        quotientPullback K I (TypeADiagonalFrobeniusR8.projectivePullback K I e Q
          (AddMonoidAlgebra.single y 1))
    rw [quotientPullback_monomial, GeneralLinearDiagonalWordR12.pullback_monomial,
      TypeADiagonalFrobeniusR8.projectivePullback_monomial, quotientPullback_monomial]
    rfl
  · ext

theorem word_square (e : Equiv.Perm I) (Q : ℤ) :
    word K I e.symm Q ≫ projection K I =
      projection K I ≫ TypeADiagonalFrobeniusR8.projectiveWord K I e Q := by
  have h := congrArg (fun f : ProjectiveCoordinateRing I K →ₐc[K] CoordinateAlgebra K I =>
    (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom f).op)
      (coordinate_square K I e Q)
  simpa only [word, projection, TypeADiagonalFrobeniusR8.projectiveWord,
    CommHopfAlgCat.ofHom_comp, op_comp, Functor.map_comp] using h

variable (A : Type u) [CommRing A] [Algebra K A]

theorem monomial_value (f : CoordinateAlgebra K I →ₐ[K] A) (a : I → ℤ) :
    f (AddMonoidAlgebra.single a 1) =
      ((∏ i, coordinates K I A f i ^ a i : Aˣ) : A) := by
  have h := congrArg (fun a => Additive.toMul (groupAlgebraPoints K A (I → ℤ) f a))
    (pi_eq_sum_univ' a)
  have hu : Additive.toMul (groupAlgebraPoints K A (I → ℤ) f a) =
      ∏ i, coordinates K I A f i ^ a i := by
    simpa only [map_sum, map_zsmul, toMul_sum, toMul_zsmul,
      coordinates, basisExponent] using h
  exact congrArg (fun u : Aˣ => (u : A)) hu

theorem projection_coordinates (i₀ : I) (f : CoordinateAlgebra K I →ₐ[K] A) :
    projectiveCoordinatePoints I K A i₀ (f.comp (quotientPullback K I).toAlgHom) =
      QuotientGroup.mk' (commonScalar I Aˣ).range (coordinates K I A f) := by
  have h : groupAlgebraPoints K A (Cocharacter I)
      (f.comp (quotientPullback K I).toAlgHom) =
        projectiveEvaluationRaw I Aˣ (coordinates K I A f) := by
    apply AddMonoidHom.ext
    intro y
    apply Additive.toMul.injective
    apply Units.ext
    change f (quotientPullback K I (AddMonoidAlgebra.single y 1)) =
      ((∏ i, coordinates K I A f i ^ y.val i : Aˣ) : A)
    rw [quotientPullback_monomial]
    exact monomial_value K I A f y.val
  apply (projectivePointsEquiv I Aˣ i₀).injective
  change (projectivePointsEquiv I Aˣ i₀)
      ((projectivePointsEquiv I Aˣ i₀).symm (Multiplicative.ofAdd
        (groupAlgebraPoints K A (Cocharacter I)
          (f.comp (quotientPullback K I).toAlgHom)))) =
      Multiplicative.ofAdd (projectiveEvaluationRaw I Aˣ (coordinates K I A f))
  rw [MulEquiv.apply_symm_apply, h]

theorem projection_point (i₀ : I) (B : CommAlgCat.{u} K)
    (x : (algSpec (CommRingCat.of K)).obj (op B) ⟶ (diagonalGroup K I).X) :
    projectiveCoordinatePoints I K B i₀
      (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
        (x ≫ (projection K I).hom.hom)).unop.hom) =
      QuotientGroup.mk' (commonScalar I Bˣ).range (pointCoordinates K I B x) := by
  change projectiveCoordinatePoints I K B i₀
      (((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
        (x ≫ (algSpec (CommRingCat.of K)).map
          (CommAlgCat.ofHom (quotientPullback K I).toAlgHom).op)).unop.hom) = _
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact projection_coordinates K I B i₀ _

end Feit.GeneralLinearDiagonalProjectiveR12
