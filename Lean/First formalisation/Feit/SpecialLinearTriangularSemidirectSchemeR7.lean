import Feit.SpecialLinearTriangularProductPointsR7

/-! The SAME underlying product scheme carries the actual semidirect group
law transported by the proved matrix-factorization isomorphism. Its points
are naturally the conjugation semidirect product, not the direct product.
No radical maximality or classical Levi recognition is assumed here. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearTriangularSemidirectSchemeR7
open SpecialLinearTriangularProductSchemeR7 SpecialLinearTriangularProductPointsR7
open SpecialLinearWeightedTriangularR6 SpecialLinearWeightBlocksR6

universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I] (w : I → ℤ)

def semidirectGroup : Grp (Over (Spec (CommRingCat.of K))) where
  X := productScheme K I w
  grp := GrpObj.ofIso (productIso K I w).symm

def groupIso : semidirectGroup K I w ≅ SpecialLinearTriangularSchemeR6.specialGroup K I w := by
  letI : GrpObj (productScheme K I w) := GrpObj.ofIso (productIso K I w).symm
  exact (Grp.mkIso' (productIso K I w).symm).symm

theorem groupIso_underlying : (groupIso K I w).hom.hom.hom=(productIso K I w).hom := rfl

def postEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (semidirectGroup K I w).X) ≃*
      ((algSpec (CommRingCat.of K)).obj (op A) ⟶
        (SpecialLinearTriangularSchemeR6.specialGroup K I w).X) where
  toFun f := f ≫ (groupIso K I w).hom.hom.hom
  invFun f := f ≫ (groupIso K I w).inv.hom.hom
  left_inv f := by
    change (f ≫ (productIso K I w).hom) ≫ (productIso K I w).inv=f
    simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  right_inv f := by
    change (f ≫ (productIso K I w).inv) ≫ (productIso K I w).hom=f
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  map_mul' f g := MonObj.mul_comp f g (groupIso K I w).hom.hom.hom

def pointMulEquiv (A : CommAlgCat.{u} K) :
    ((algSpec (CommRingCat.of K)).obj (op A) ⟶ (semidirectGroup K I w).X) ≃*
      SemidirectProduct (strictKernel I w A) (specialCentralizer I w A)
        (SpecialLinearTriangularSemidirectR7.action I w A) :=
  (postEquiv K I w A).trans ((SpecialLinearTriangularSchemeR6.pointEquiv K I w A).trans
    (SpecialLinearTriangularSemidirectR7.equiv I w A).symm)

theorem pointMulEquiv_apply (A : CommAlgCat.{u} K)
    (f : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (semidirectGroup K I w).X) :
    pointMulEquiv K I w A f=
      ⟨SpecialLinearStrictSchemeR6.pointEquiv K I w A (f ≫ prod.fst),
       SpecialLinearCentralizerSchemeR6.pointEquiv K I w A (f ≫ prod.snd)⟩ := by
  apply (SpecialLinearTriangularSemidirectR7.equiv I w A).injective
  change SpecialLinearTriangularSemidirectR7.equiv I w A
    ((SpecialLinearTriangularSemidirectR7.equiv I w A).symm
      (SpecialLinearTriangularSchemeR6.pointEquiv K I w A
        (f ≫ (productIso K I w).hom)))=_
  rw [MulEquiv.apply_symm_apply]
  exact productIso_point K I w A f

theorem point_multiplication (A : CommAlgCat.{u} K)
    (f g : (algSpec (CommRingCat.of K)).obj (op A) ⟶ (semidirectGroup K I w).X) :
    pointMulEquiv K I w A (f*g)=
      ⟨(pointMulEquiv K I w A f).left *
          SpecialLinearTriangularSemidirectR7.action I w A
            (pointMulEquiv K I w A f).right (pointMulEquiv K I w A g).left,
        (pointMulEquiv K I w A f).right*(pointMulEquiv K I w A g).right⟩ :=
  (pointMulEquiv K I w A).map_mul f g

end Feit.SpecialLinearTriangularSemidirectSchemeR7
