import Feit.SpecialLinearTriangularFactorizationR7
import Feit.SpecialLinearStrictSchemeR6
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-! Genuine underlying scheme factorization of the actual weighted SL
triangular group as strict kernel times diagonal centralizer. The product is
categorical over the base scheme and the factor map is literal matrix
multiplication. This alone does not assert radical maximality or Levi status. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularProductSchemeR7
open SpecialLinearWeightedTriangularR6 SpecialLinearWeightBlocksR6
open SpecialLinearStrictEntriesR6 SpecialLinearTriangularFactorizationR7

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

abbrev productObject : (CommAlgCat.{u} K)ᵒᵖ :=
  SpecialLinearStrictHopfR6.coordinateObject K I w ⨯
    SpecialLinearCentralizerHopfR6.coordinateObject K I w

def toFactors (A : CommAlgCat.{u} K) (f : op A ⟶ productObject K I w) :
    strictKernel I w A × specialCentralizer I w A :=
  (SpecialLinearStrictHopfR6.pointMulEquiv K I w A (f ≫ prod.fst),
    SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A (f ≫ prod.snd))

def fromFactors (A : CommAlgCat.{u} K) (x : strictKernel I w A × specialCentralizer I w A) :
    op A ⟶ productObject K I w :=
  prod.lift ((SpecialLinearStrictHopfR6.pointMulEquiv K I w A).symm x.1)
    ((SpecialLinearCentralizerHopfR6.pointMulEquiv K I w A).symm x.2)

theorem fromFactors_toFactors (A : CommAlgCat.{u} K) (f : op A ⟶ productObject K I w) :
    fromFactors K I w A (toFactors K I w A f)=f := by
  apply prod.hom_ext
  · simp only [fromFactors,toFactors,prod.lift_fst,MulEquiv.symm_apply_apply]
  · simp only [fromFactors,toFactors,prod.lift_snd,MulEquiv.symm_apply_apply]

theorem toFactors_fromFactors (A : CommAlgCat.{u} K)
    (x : strictKernel I w A × specialCentralizer I w A) :
    toFactors K I w A (fromFactors K I w A x)=x := by
  apply Prod.ext
  · simp only [toFactors,fromFactors,prod.lift_fst,MulEquiv.apply_symm_apply]
  · simp only [toFactors,fromFactors,prod.lift_snd,MulEquiv.apply_symm_apply]

theorem toFactors_comp (A B : CommAlgCat.{u} K)
    (f : op A ⟶ productObject K I w) (g : A ⟶ B) :
    toFactors K I w B (g.op ≫ f)=
      (kernelMap I w g.hom.toRingHom (toFactors K I w A f).1,
        SpecialLinearWeightBlocksR6.specialMap I w g.hom.toRingHom (toFactors K I w A f).2) := by
  apply Prod.ext
  · change SpecialLinearStrictCoordinateR6.toKernel K I w
      (((g.op ≫ f) ≫ prod.fst).unop.hom)=_
    rw [Category.assoc]
    exact SpecialLinearStrictCoordinateR6.toKernel_comp K I w
      (f ≫ prod.fst).unop.hom g.hom
  · change SpecialLinearCentralizerCoordinateR6.toSpecial K I w
      (((g.op ≫ f) ≫ prod.snd).unop.hom)=_
    rw [Category.assoc]
    exact SpecialLinearCentralizerCoordinateR6.toSpecial_comp K I w
      (f ≫ prod.snd).unop.hom g.hom

def productPoints : ((CommAlgCat.{u} K)ᵒᵖ)ᵒᵖ ⥤ Type u where
  obj A := strictKernel I w A.unop.unop × specialCentralizer I w A.unop.unop
  map f := ↾fun x => (kernelMap I w f.unop.unop.hom.toRingHom x.1,
    SpecialLinearWeightBlocksR6.specialMap I w f.unop.unop.hom.toRingHom x.2)
  map_id A := rfl
  map_comp f g := rfl

def productRepresented : (productPoints K I w).RepresentableBy (productObject K I w) where
  homEquiv {X} :=
    { toFun := toFactors K I w X.unop
      invFun := fromFactors K I w X.unop
      left_inv := fromFactors_toFactors K I w X.unop
      right_inv := toFactors_fromFactors K I w X.unop }
  homEquiv_comp f g := toFactors_comp K I w _ _ g f.unop

def matrixPointsIso : productPoints K I w ≅
    SpecialLinearTriangularHopfR6.points K I w ⋙ forget MonCat :=
  NatIso.ofComponents (fun A => (factorEquiv I w A.unop.unop).toIso)
    (fun f => by
      ext x
      exact (factorEquiv_natural I w f.unop.unop.hom.toRingHom x).symm)

def representedPointsIso : yoneda.obj (productObject K I w) ≅
    yoneda.obj (SpecialLinearTriangularHopfR6.coordinateObject K I w) :=
  (productRepresented K I w).toIso ≪≫ matrixPointsIso K I w ≪≫
    (SpecialLinearTriangularHopfR6.represented K I w).toIso.symm

def coordinateIso : productObject K I w ≅
    SpecialLinearTriangularHopfR6.coordinateObject K I w :=
  Yoneda.fullyFaithful.preimageIso (representedPointsIso K I w)

theorem coordinateIso_point (A : CommAlgCat.{u} K) (f : op A ⟶ productObject K I w) :
    SpecialLinearTriangularHopfR6.pointMulEquiv K I w A (f ≫ (coordinateIso K I w).hom)=
      factorEquiv I w A (toFactors K I w A f) := by
  have h := congrArg (fun α => α.app (op (op A)) f)
    (Yoneda.fullyFaithful.map_preimage (representedPointsIso K I w).hom)
  change (f ≫ (coordinateIso K I w).hom)=
    (SpecialLinearTriangularHopfR6.pointMulEquiv K I w A).symm
      (factorEquiv I w A (toFactors K I w A f)) at h
  rw [h,MulEquiv.apply_symm_apply]

def coordinateSchemeIso : (algSpec (CommRingCat.of K)).obj (productObject K I w) ≅
    (SpecialLinearTriangularSchemeR6.specialGroup K I w).X :=
  (algSpec (CommRingCat.of K)).mapIso (coordinateIso K I w)

local instance specMonoidal : (algSpec (CommRingCat.of K)).Monoidal :=
  (braidedAlgSpec (R := CommRingCat.of K)).toMonoidal

def underlyingProductIso : (algSpec (CommRingCat.of K)).obj (productObject K I w) ≅
    (SpecialLinearStrictSchemeR6.kernelGroup K I w).X ⨯
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X :=
  Limits.PreservesLimitPair.iso (algSpec (CommRingCat.of K))
    (SpecialLinearStrictHopfR6.coordinateObject K I w)
    (SpecialLinearCentralizerHopfR6.coordinateObject K I w)

/-- This is an isomorphism of schemes over K, not a direct-product group
isomorphism: the group law is the strict/diagonal semidirect law. -/
def productIso :
    (SpecialLinearStrictSchemeR6.kernelGroup K I w).X ⨯
      (SpecialLinearCentralizerSchemeR6.specialGroup K I w).X ≅
        (SpecialLinearTriangularSchemeR6.specialGroup K I w).X :=
  (underlyingProductIso K I w).symm ≪≫ coordinateSchemeIso K I w

theorem coordinateSchemeIso_point (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶
      (algSpec (CommRingCat.of K)).obj (productObject K I w)) :
    SpecialLinearTriangularSchemeR6.pointEquiv K I w A
      (f ≫ (coordinateSchemeIso K I w).hom)=
      factorEquiv I w A (toFactors K I w A
        ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage f)) := by
  change SpecialLinearTriangularHopfR6.pointMulEquiv K I w A
    ((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage
      (f ≫ (algSpec (CommRingCat.of K)).map (coordinateIso K I w).hom))=_
  rw [Functor.FullyFaithful.preimage_comp,Functor.FullyFaithful.preimage_map]
  exact coordinateIso_point K I w A _

end Feit.SpecialLinearTriangularProductSchemeR7
