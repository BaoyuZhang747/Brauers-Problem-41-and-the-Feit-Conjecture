import Feit.SpecialLinearLeviRestrictionR8
import Feit.SpecialLinearInnerGraphSchemeR8

/-! Actual base-field centralizer membership gives inner preservation of the
same conjugated Levi over every algebra. Both directions therefore define an
actual lower scheme automorphism, with the literal ambient inclusion square. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLeviInnerR8
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearWeightBlocksR6 GeneralLinearWeightCentralizerR6
open GeneralLinearInnerSchemeR7 SpecialLinearInnerGraphSchemeR8
open SpecialLinearLeviRestrictionR8
universe u
variable (K I : Type u) [CommRing K] [Fintype I] [DecidableEq I]
  (w : I → ℤ) (C g : GeneralLinearGroup I K)

theorem conjugation_all (A : Type u) [CommRing A] [Algebra K A]
    (s : SpecialLinearGroup I A) :
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)).symm
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I g A)
        (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A) s)) =
    SpecialLinearConjugateCoordinatesR7.conjugation I A
      (baseMatrix K I (C⁻¹*g*C) A) s := by
  apply SpecialLinearGroup.toGL_injective
  change SpecialLinearGroup.toGL
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)⁻¹
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I g A)
        (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A) s))) = _
  simp only [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    baseMatrix,map_mul,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc]

theorem conjugation_mem (hg : C⁻¹*g*C ∈ centralizer I w K)
    (A : Type u) [CommRing A] [Algebra K A]
    (s : SpecialLinearGroup I A) (hs : s∈specialCentralizer I w A) :
    (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A)).symm
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I g A)
        (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix K I C A) s)) ∈
      specialCentralizer I w A := by
  rw [conjugation_all]
  change SpecialLinearGroup.toGL _∈centralizer I w A
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  have hm : baseMatrix K I (C⁻¹*g*C) A ∈ centralizer I w A :=
    (GeneralLinearWeightCentralizerR6.map I w (algebraMap K A) ⟨_,hg⟩).property
  exact (centralizer I w A).mul_mem ((centralizer I w A).mul_mem hm hs)
    ((centralizer I w A).inv_mem hm)

theorem preserves_inner (hg : C⁻¹*g*C ∈ centralizer I w K) :
    Preserves K I w C (innerAut K I g).hom := by
  intro A f
  rw [←Category.assoc,innerAut_point,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point]
  exact conjugation_mem K I w C g hg A _ (pointEquiv K I w A f).property

theorem inverse_mem (hg : C⁻¹*g*C ∈ centralizer I w K) :
    C⁻¹*g⁻¹*C ∈ centralizer I w K := by
  simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc] using (centralizer I w K).inv_mem hg

theorem preserves_inverse (hg : C⁻¹*g*C ∈ centralizer I w K) :
    Preserves K I w C (innerAut K I g).inv := by
  have hi : innerAut K I (g⁻¹)=(innerAut K I g)⁻¹ := (innerHom K I).map_inv g
  have h := preserves_inner K I w C (g⁻¹) (inverse_mem K I w C g hg)
  rw [hi] at h
  exact h

def lowerInner (hg : C⁻¹*g*C ∈ centralizer I w K) : Aut (specialGroup K I w) :=
  restrictIso K I w C (innerAut K I g)
    (preserves_inner K I w C g hg) (preserves_inverse K I w C g hg)

theorem lowerInner_square (hg : C⁻¹*g*C ∈ centralizer I w K) :
    SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C ≫ (innerAut K I g).hom =
      (lowerInner K I w C g hg).hom ≫ SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C :=
  restrictIso_square K I w C (innerAut K I g)
    (preserves_inner K I w C g hg) (preserves_inverse K I w C g hg)

theorem inner_mem_normalizer (hg : C⁻¹*g*C ∈ centralizer I w K) :
    innerAut K I g ∈ SchemeAutomorphismNormalizerR8.normalizer
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w C) :=
  ⟨lowerInner K I w C g hg,lowerInner_square K I w C g hg⟩

end Feit.SpecialLinearLeviInnerR8
