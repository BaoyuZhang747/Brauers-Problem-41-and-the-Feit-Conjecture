import Feit.SpecialLinearNaturalSchemeMapR8
import Mathlib.FieldTheory.Finite.Basic

/-! Canonical Frobenius on the literal weighted determinant-one group over a
finite field. Its formula holds on every commutative test algebra. The existing
weighted representability is reused; no algebraic closure, selected map,
finite-model Domain, Lang conclusion or new reference input is assumed.
Base-change and the original finite-word applications remain separate. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearWeightedFrobeniusR69
open SpecialLinearCentralizerHopfR6 SpecialLinearWeightBlocksR6
open SpecialLinearCentralizerSchemeR6
variable (F I : Type) [Field F] [Fintype F] [Fintype I] [DecidableEq I]
  (w : I → ℤ)

private def pointPower (A : Type) [CommRing A] [Algebra F A] :
    specialCentralizer I w A →* specialCentralizer I w A :=
  specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom

private theorem pointPower_natural (A B : Type) [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] (f : A →ₐ[F] B)
    (g : specialCentralizer I w A) :
    specialMap I w f.toRingHom (pointPower F I w A g) =
      pointPower F I w B (specialMap I w f.toRingHom g) := by
  apply Subtype.ext
  apply Subtype.ext
  ext i j
  change f (g.val.val i j ^ Fintype.card F) =
    (f (g.val.val i j)) ^ Fintype.card F
  exact map_pow f (g.val.val i j) (Fintype.card F)

private def pointsMap : points F I w ⟶ points F I w where
  app A := MonCat.ofHom (pointPower F I w A.unop.unop)
  naturality := by
    intro X Y f
    apply MonCat.hom_ext
    apply MonoidHom.ext
    intro g
    exact (pointPower_natural F I w _ _ f.unop.unop.hom g).symm

private def representedMap :
    yonedaMon.obj (Mon.mk (coordinateObject F I w)) ⟶
      yonedaMon.obj (Mon.mk (coordinateObject F I w)) :=
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject F I w)
    (points F I w) (represented F I w)).hom ≫
    pointsMap F I w ≫
  (yonedaMonObjIsoOfRepresentableBy (coordinateObject F I w)
    (points F I w) (represented F I w)).inv

private def coordinateMonMap : Mon.mk (coordinateObject F I w) ⟶
    Mon.mk (coordinateObject F I w) :=
  yonedaMonFullyFaithful.preimage (representedMap F I w)

private def coordinateGroupMap : Grp.mk (coordinateObject F I w) ⟶
    Grp.mk (coordinateObject F I w) :=
  (Grp.fullyFaithfulForget₂Mon ((CommAlgCat F)ᵒᵖ)).preimage (coordinateMonMap F I w)

private theorem coordinateGroupMap_point (A : CommAlgCat F)
    (f : op A ⟶ coordinateObject F I w) :
    pointMulEquiv F I w A (f ≫ (coordinateGroupMap F I w).hom.hom) =
      pointPower F I w A (pointMulEquiv F I w A f) := by
  have hh := congrArg (fun α => ((α.app (op (op A))).hom f))
    (yonedaMonFullyFaithful.map_preimage (representedMap F I w))
  change (f ≫ (coordinateGroupMap F I w).hom.hom) =
    (pointMulEquiv F I w A).symm
      (pointPower F I w A (pointMulEquiv F I w A f)) at hh
  rw [hh, MulEquiv.apply_symm_apply]

local instance specMonoidal : (algSpec (CommRingCat.of F)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of F)).toMonoidal

/-- The constructed endomorphism of the SAME weighted finite-field group. -/
def frobenius : End (specialGroup F I w) :=
  ((algSpec (CommRingCat.of F)).mapGrp).map (coordinateGroupMap F I w)

/-- Its literal weighted matrix formula, on every test algebra. -/
theorem frobenius_point (A : CommAlgCat F)
    (x : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I w).X) :
    pointEquiv F I w A (x ≫ (frobenius F I w).hom.hom) =
      specialMap I w (FiniteField.frobeniusAlgHom F A).toRingHom
        (pointEquiv F I w A x) := by
  change pointMulEquiv F I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of F)).preimage
      (x ≫ (algSpec (CommRingCat.of F)).map (coordinateGroupMap F I w).hom.hom)) =
    pointPower F I w A (pointEquiv F I w A x)
  rw [Functor.FullyFaithful.preimage_comp, Functor.FullyFaithful.preimage_map]
  exact coordinateGroupMap_point F I w A _

/-- The exact Frobenius law needed by the finite-model interface. No
reducedness or field-points restriction is placed on the test algebra. -/
theorem frobenius_all_test (A : CommAlgCat F)
    (x : (algSpec (CommRingCat.of F)).obj (op A) ⟶ (specialGroup F I w).X) :
    x ≫ (frobenius F I w).hom.hom =
      (algSpec (CommRingCat.of F)).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom F A)).op ≫ x := by
  apply (pointEquiv F I w A).injective
  rw [frobenius_point, pointEquiv_comp]
  rfl

end Feit.SpecialLinearWeightedFrobeniusR69
