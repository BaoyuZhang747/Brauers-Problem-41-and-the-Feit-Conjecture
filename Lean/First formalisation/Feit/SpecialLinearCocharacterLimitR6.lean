import Feit.GeneralLinearCocharacterLimitR6
import Feit.SpecialLinearLaurentCentralizerR6

/-! For the same balanced cocharacter the polynomial extension lies in SL
whenever the original matrix does. The determinant-one condition is derived
from the actual Laurent conjugation equality and polynomial-map injectivity. -/

noncomputable section
open scoped Classical Polynomial BigOperators
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearCocharacterLimitR6
open Matrix GeneralLinearWeightedTriangularR6 GeneralLinearCocharacterLimitR6

variable (I : Type*) [Fintype I] [DecidableEq I] (w : I → ℤ)
  (A : Type*) [CommRing A]

theorem toGL_map {B : Type*} [CommRing B] (f : A →+* B) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map f g)=GeneralLinearGroup.map f (SpecialLinearGroup.toGL g) :=
  Units.ext rfl

def conjugation (hw : ∑i,w i=0) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup I (LaurentPolynomial A) :=
  SpecialLinearLaurentCentralizerR6.coordinates I w A hw * SpecialLinearGroup.map LaurentPolynomial.C g *
    (SpecialLinearLaurentCentralizerR6.coordinates I w A hw)⁻¹

theorem conjugation_toGL (hw : ∑i,w i=0) (g : SpecialLinearGroup I A) :
    SpecialLinearGroup.toGL (conjugation I w A hw g)=
      GeneralLinearCocharacterLimitR6.conjugation I w A (SpecialLinearGroup.toGL g) := by
  simp only [conjugation,map_mul,map_inv,SpecialLinearLaurentCentralizerR6.coordinates_toGL,toGL_map]
  rfl

theorem extension_det (g : SpecialLinearGroup I A)
    (hg:SpecialLinearGroup.toGL g∈triangularGroup I w A) :
    (polynomialExtension I w A ⟨SpecialLinearGroup.toGL g,hg⟩).val.det=1 := by
  have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL g)=1 := Units.ext g.property
  have hc : GeneralLinearGroup.det
      (GeneralLinearCocharacterLimitR6.conjugation I w A (SpecialLinearGroup.toGL g))=1 := by
    simp only [GeneralLinearCocharacterLimitR6.conjugation,map_mul,map_inv,
      GeneralLinearGroup.map_det,hd,map_one,mul_one,mul_inv_cancel]
  have h := congrArg GeneralLinearGroup.det
    (polynomialExtension_map I w A ⟨SpecialLinearGroup.toGL g,hg⟩)
  rw [GeneralLinearGroup.map_det,hc] at h
  apply Polynomial.toLaurent_injective
  rw [map_one]
  exact congrArg Units.val h

def extension (g : SpecialLinearGroup I A) (hg:SpecialLinearGroup.toGL g∈triangularGroup I w A) :
    SpecialLinearGroup I A[X] :=
  ⟨(polynomialExtension I w A ⟨SpecialLinearGroup.toGL g,hg⟩).val,extension_det I w A g hg⟩

theorem extension_toGL (g : SpecialLinearGroup I A)
    (hg:SpecialLinearGroup.toGL g∈triangularGroup I w A) :
    SpecialLinearGroup.toGL (extension I w A g hg)=
      polynomialExtension I w A ⟨SpecialLinearGroup.toGL g,hg⟩ := Units.ext rfl

theorem extension_map (hw : ∑i,w i=0) (g : SpecialLinearGroup I A)
    (hg:SpecialLinearGroup.toGL g∈triangularGroup I w A) :
    SpecialLinearGroup.map Polynomial.toLaurent (extension I w A g hg)=conjugation I w A hw g := by
  apply SpecialLinearGroup.toGL_injective
  rw [toGL_map,extension_toGL,polynomialExtension_map,conjugation_toGL]

theorem extends_iff (hw : ∑i,w i=0) (g : SpecialLinearGroup I A) :
    (∃ h : SpecialLinearGroup I A[X],SpecialLinearGroup.map Polynomial.toLaurent h=conjugation I w A hw g) ↔
      SpecialLinearGroup.toGL g∈triangularGroup I w A := by
  constructor
  · rintro ⟨h,hh⟩
    apply (GeneralLinearCocharacterLimitR6.extends_iff I w A (SpecialLinearGroup.toGL g)).mp
    refine ⟨SpecialLinearGroup.toGL h,?_⟩
    rw [← toGL_map,hh,conjugation_toGL]
  · intro hg
    exact ⟨extension I w A g hg,extension_map I w A hw g hg⟩

theorem extension_at_zero (g : SpecialLinearGroup I A)
    (hg:SpecialLinearGroup.toGL g∈triangularGroup I w A) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map (Polynomial.evalRingHom 0) (extension I w A g hg))=
      (projection I w A ⟨SpecialLinearGroup.toGL g,hg⟩).val := by
  rw [toGL_map,extension_toGL,GeneralLinearCocharacterLimitR6.extension_at_zero]

end Feit.SpecialLinearCocharacterLimitR6
