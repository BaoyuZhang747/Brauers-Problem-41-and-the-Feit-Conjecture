import Feit.SpecialLinearTriangularProductSchemeR7
import Feit.SpecialLinearTriangularSemidirectR7

/-! The scheme product isomorphism is exactly multiplication of the original
strict and diagonal matrices, on every base algebra. The inverse recovers
strictPart and the same diagonal projection; no point-density argument occurs. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularProductPointsR7
open SpecialLinearTriangularProductSchemeR7 SpecialLinearTriangularFactorizationR7
open SpecialLinearWeightedTriangularR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev productScheme := (SpecialLinearStrictSchemeR6.kernelGroup K I w).X ⨯
  (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X

theorem strict_projection (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ productScheme K I w) :
    SpecialLinearStrictSchemeR6.pointEquiv K I w A (f ≫ prod.fst)=
      (toFactors K I w A ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
        (f ≫ (underlyingProductIso K I w).inv))).1 := by
  have hp : (f ≫ (underlyingProductIso K I w).inv) ≫
      (algSpec (CommRingCat.of K)).map
        (prod.fst : productObject K I w ⟶ SpecialLinearStrictHopfR6.coordinateObject K I w)=
      f ≫ prod.fst := by
    rw [← prodComparison_fst]
    change (f ≫ (underlyingProductIso K I w).inv) ≫
      ((underlyingProductIso K I w).hom ≫ prod.fst)=_
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← hp]
  change SpecialLinearStrictHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      ((f ≫ (underlyingProductIso K I w).inv) ≫
        (algSpec (CommRingCat.of K)).map prod.fst))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem diagonal_projection (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ productScheme K I w) :
    SpecialLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ prod.snd)=
      (toFactors K I w A ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
        (f ≫ (underlyingProductIso K I w).inv))).2 := by
  have hp : (f ≫ (underlyingProductIso K I w).inv) ≫
      (algSpec (CommRingCat.of K)).map
        (prod.snd : productObject K I w ⟶ SpecialLinearCentralizerHopfR6.coordinateObject K I w)=
      f ≫ prod.snd := by
    rw [← prodComparison_snd]
    change (f ≫ (underlyingProductIso K I w).inv) ≫
      ((underlyingProductIso K I w).hom ≫ prod.snd)=_
    simp only [Category.assoc,Iso.inv_hom_id_assoc]
  rw [← hp]
  change SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      ((f ≫ (underlyingProductIso K I w).inv) ≫
        (algSpec (CommRingCat.of K)).map prod.snd))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  rfl

theorem productIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ productScheme K I w) :
    SpecialLinearTriangularSchemeR6.pointEquiv K I w A
      (f ≫ (productIso K I w).hom)=
      (SpecialLinearStrictSchemeR6.pointEquiv K I w A (f ≫ prod.fst)).val *
        inclusion I w A (SpecialLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ prod.snd)) := by
  change SpecialLinearTriangularSchemeR6.pointEquiv K I w A
    ((f ≫ (underlyingProductIso K I w).inv) ≫ (coordinateSchemeIso K I w).hom)=_
  rw [coordinateSchemeIso_point,strict_projection,diagonal_projection]
  rfl

theorem productIso_inv_points (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) :
    (SpecialLinearStrictSchemeR6.pointEquiv K I w A
      ((f ≫ (productIso K I w).inv) ≫ prod.fst),
      SpecialLinearCentralizerSchemeR6.pointEquiv K I w A
        ((f ≫ (productIso K I w).inv) ≫ prod.snd))=
      (strictPart I w A (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f),
        projection I w A (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f)) := by
  apply (factorEquiv I w A).injective
  change _=factorEquiv I w A ((factorEquiv I w A).symm
    (SpecialLinearTriangularSchemeR6.pointEquiv K I w A f))
  rw [Equiv.apply_symm_apply]
  have h := productIso_point K I w A (f ≫ (productIso K I w).inv)
  simpa only [factorEquiv_apply,Category.assoc,Iso.inv_hom_id,Category.comp_id] using h.symm

end Feit.SpecialLinearTriangularProductPointsR7
