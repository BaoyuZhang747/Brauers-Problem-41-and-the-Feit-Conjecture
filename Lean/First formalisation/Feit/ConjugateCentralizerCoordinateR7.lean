import Feit.GeneralLinearConjugateCentralizerSchemeR7

/-! The actual defining coordinate ideals of the SAME embedded conjugate
centralizers. These are concrete kernels of surjective coordinate maps,
with the literal ambient inclusion retained. No descent input is assumed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.ConjugateCentralizerCoordinateR7
open GeneralLinearCoordinateAlgebraR6 GeneralLinearCentralizerCoordinateR6
open GeneralLinearInnerSchemeR7

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (h : GeneralLinearGroup I K)

def coordinateAut : CoordinateRing K I ≃ₐ[K] CoordinateRing K I :=
  CommAlgCat.algEquivOfIso
    (((Grp.forget ((CommAlgCat.{u} K)ᵒᵖ)).mapIso (coordinateGroupIso K I h)).unop)

def quotient : CoordinateRing K I →ₐ[K] CentralizerRing K I w :=
  (quotientMap K I w).comp (coordinateAut K I h).toAlgHom

def equationIdeal : Ideal (CoordinateRing K I) := RingHom.ker (quotient K I w h).toRingHom

theorem quotient_surjective : Function.Surjective (quotient K I w h) :=
  Ideal.Quotient.mk_surjective.comp (coordinateAut K I h).surjective

theorem equationIdeal_mem (x : CoordinateRing K I) : x ∈ equationIdeal K I w h ↔
    coordinateAut K I h x ∈ GeneralLinearCentralizerCoordinateR6.equationIdeal K I w :=
  Ideal.Quotient.eq_zero_iff_mem

def quotientEquiv : (CoordinateRing K I ⧸ equationIdeal K I w h) ≃ₐ[K]
    CentralizerRing K I w :=
  Ideal.quotientKerAlgEquivOfSurjective (quotient_surjective K I w h)

theorem quotientEquiv_mk (x : CoordinateRing K I) :
    quotientEquiv K I w h (Ideal.Quotient.mk (equationIdeal K I w h) x) =
      quotient K I w h x :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ x

theorem inclusion_underlying :
    (GeneralLinearConjugateCentralizerSchemeR7.inclusion K I w h).hom.hom.left =
      Spec.map (CommRingCat.ofHom (quotient K I w h).toRingHom) := by
  change (GeneralLinearCentralizerSchemeR6.inclusion K I w).hom.hom.left ≫
    (schemeIso K I h).hom.hom.hom.left = _
  rw [GeneralLinearCentralizerSchemeR6.inclusion_underlying]
  change Spec.map (CommRingCat.ofHom (quotientMap K I w).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (coordinateAut K I h).toAlgHom.toRingHom) = _
  rw [← Spec.map_comp]
  rfl

theorem quotient_point (A : CommAlgCat.{u} K) (f : CentralizerRing K I w →ₐ[K] A) :
    toMatrix K I (f.comp (quotient K I w h)) =
      conjugation K I h A (toCentralizer K I w f).val := by
  exact coordinateGroupIso_point K I h A
    (CommAlgCat.ofHom (f.comp (quotientMap K I w))).op

def specialQuotient : CoordinateRing K I →ₐ[K]
    SpecialLinearCentralizerCoordinateR6.SpecialRing K I w :=
  (SpecialLinearCentralizerCoordinateR6.specialQuotient K I w).comp (quotient K I w h)

def specialIdeal : Ideal (CoordinateRing K I) :=
  RingHom.ker (specialQuotient K I w h).toRingHom

theorem specialQuotient_surjective : Function.Surjective (specialQuotient K I w h) :=
  Ideal.Quotient.mk_surjective.comp (quotient_surjective K I w h)

def specialQuotientEquiv : (CoordinateRing K I ⧸ specialIdeal K I w h) ≃ₐ[K]
    SpecialLinearCentralizerCoordinateR6.SpecialRing K I w :=
  Ideal.quotientKerAlgEquivOfSurjective (specialQuotient_surjective K I w h)

theorem special_inclusion_underlying :
    (GeneralLinearConjugateCentralizerSchemeR7.specialInclusion K I w h).hom.hom.left =
      Spec.map (CommRingCat.ofHom (specialQuotient K I w h).toRingHom) := by
  change (SpecialLinearCentralizerSchemeR6.inclusion K I w).hom.hom.left ≫
    (GeneralLinearConjugateCentralizerSchemeR7.inclusion K I w h).hom.hom.left = _
  rw [SpecialLinearCentralizerSchemeR6.inclusion_underlying, inclusion_underlying]
  rw [← Spec.map_comp]
  rfl

end Feit.ConjugateCentralizerCoordinateR7
