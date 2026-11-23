import Feit.GeneralLinearInnerSchemeR7
import Feit.SpecialLinearWeightProperR6

/-! Literal determinant-one conjugation and reindexing over every
commutative base algebra. No field-only or rational-point comparison is
used: the pullback is exactly reindex inverse of h inverse times g times h. -/
noncomputable section
namespace Feit.SpecialLinearConjugateCoordinatesR7
open Matrix
universe u

variable (I J : Type u) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : Type u) [CommRing A]

def conjugation (h : GeneralLinearGroup I A) : MulAut (SpecialLinearGroup I A) where
  toFun g := ⟨h.val*g.val*h.inv,(Matrix.det_units_conj h g.val).trans g.property⟩
  invFun g := ⟨h.inv*g.val*h.val,(Matrix.det_units_conj h⁻¹ g.val).trans g.property⟩
  left_inv g := by
    apply Subtype.ext
    change h.inv*(h.val*g.val*h.inv)*h.val=g.val
    simp only [←mul_assoc,h.inv_val,one_mul]
    rw [mul_assoc,h.inv_val,mul_one]
  right_inv g := by
    apply Subtype.ext
    change h.val*(h.inv*g.val*h.val)*h.inv=g.val
    simp only [←mul_assoc,h.val_inv,one_mul]
    rw [mul_assoc,h.val_inv,mul_one]
  map_mul' g k := by
    apply Subtype.ext
    change h.val*(g.val*k.val)*h.inv=(h.val*g.val*h.inv)*(h.val*k.val*h.inv)
    simp only [mul_assoc,←mul_assoc h.inv h.val,h.inv_val,one_mul]

theorem conjugation_toGL (h : GeneralLinearGroup I A) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (conjugation I A h g)=h*SpecialLinearGroup.toGL g*h⁻¹ :=
  Units.ext rfl

def reindex (v : I ≃ J) : SpecialLinearGroup I A ≃* SpecialLinearGroup J A where
  toFun g := ⟨Matrix.reindex v v g.val,(Matrix.det_reindex_self v g.val).trans g.property⟩
  invFun g := ⟨Matrix.reindex v.symm v.symm g.val,
    (Matrix.det_reindex_self v.symm g.val).trans g.property⟩
  left_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  right_inv g := by
    apply Subtype.ext
    ext i j
    simp [Matrix.reindex_apply]
  map_mul' g k := Subtype.ext ((Matrix.reindexRingEquiv A v).map_mul g.val k.val)

theorem reindex_toGL (v : I ≃ J) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (reindex I J A v g)=
      Units.mapEquiv (Matrix.reindexRingEquiv A v).toMulEquiv (SpecialLinearGroup.toGL g) :=
  Units.ext rfl

theorem toGL_map {B : Type u} [CommRing B] (f : A →+* B) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map f g)=
      GeneralLinearGroup.map f (SpecialLinearGroup.toGL g) := Units.ext rfl

variable (L : Type u) [CommRing L] (v : J ≃ I) (h : GeneralLinearGroup I L)
  [Algebra L A]

def pullback : SpecialLinearGroup I A ≃* SpecialLinearGroup J A :=
  (conjugation I A (GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹).trans
    (reindex I J A v.symm)

theorem pullback_toGL (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (pullback I J A L v h g)=
      Units.mapEquiv (Matrix.reindexRingEquiv A v.symm).toMulEquiv
        ((GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹ * SpecialLinearGroup.toGL g *
          GeneralLinearInnerSchemeR7.baseMatrix L I h A) := by
  rw [pullback,MulEquiv.trans_apply,reindex_toGL,conjugation_toGL,inv_inv]

variable (B : Type u) [CommRing B] [Algebra L B]

theorem pullback_natural (f : A →ₐ[L] B) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.map f.toRingHom (pullback I J A L v h g)=
      pullback I J B L v h (SpecialLinearGroup.map f.toRingHom g) := by
  apply SpecialLinearGroup.toGL_injective
  rw [toGL_map,pullback_toGL,pullback_toGL]
  have hm := GeneralLinearInnerSchemeR7.baseMatrix_natural L I h A B f
  have hi : GeneralLinearGroup.map f.toRingHom
      (GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹=
        (GeneralLinearInnerSchemeR7.baseMatrix L I h B)⁻¹ := (map_inv _ _).trans (congrArg Inv.inv hm)
  have hc : GeneralLinearGroup.map f.toRingHom
      ((GeneralLinearInnerSchemeR7.baseMatrix L I h A)⁻¹ * SpecialLinearGroup.toGL g *
        GeneralLinearInnerSchemeR7.baseMatrix L I h A)=
      (GeneralLinearInnerSchemeR7.baseMatrix L I h B)⁻¹ *
        SpecialLinearGroup.toGL (SpecialLinearGroup.map f.toRingHom g) *
          GeneralLinearInnerSchemeR7.baseMatrix L I h B := by
    rw [map_mul,map_mul,hi,hm,toGL_map]
  apply Units.ext
  exact congrArg (Matrix.reindex v.symm v.symm) (congrArg Units.val hc)

end Feit.SpecialLinearConjugateCoordinatesR7
