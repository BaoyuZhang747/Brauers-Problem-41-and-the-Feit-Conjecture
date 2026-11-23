import Feit.SpecialLinearLeviInnerR8
import Feit.SpecialLinearLeviPolynomialR8
import Feit.SpecialLinearStrictSchemeNormalizerR8

/-! Actual equality-weight Levi normalizers. Inverse transpose and every
fiber-preserving permutation preserve the literal Levi over all algebras.
The same ambient conjugator then transports these scheme inclusion squares. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearLeviNormalizerR8
open SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open SpecialLinearLeviRestrictionR8 SpecialLinearInnerGraphSchemeR8
open GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open SchemeAutomorphismNormalizerR8
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I → ℤ)

theorem conjugation_one (A : Type u) [CommRing A] :
    SpecialLinearConjugateCoordinatesR7.conjugation I A 1=MulEquiv.refl _ := by
  apply MulEquiv.ext
  intro g
  apply SpecialLinearGroup.toGL_injective
  simp only [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,
    one_mul,inv_one,mul_one,MulEquiv.refl_apply]

theorem inclusion_one : SpecialLinearConjugateAmbientSchemeR8.inclusion K I w 1=
    ambientInclusion K I w := by
  change ambientInclusion K I w ≫ (innerAut K I 1).hom=_
  rw [inner_one]
  exact Category.comp_id _

theorem preserves_graph_one : Preserves K I w 1 (graphAut K I).hom := by
  intro A f
  rw [←Category.assoc,graphAut_point,SpecialLinearConjugateAmbientSchemeR8.inclusion_point]
  simp only [GeneralLinearInnerSchemeR7.baseMatrix,map_one,conjugation_one,
    MulEquiv.refl_symm,MulEquiv.refl_apply]
  exact SpecialLinearLeviPolynomialR8.inverseTranspose_mem I w A _
    (pointEquiv K I w A f).property

theorem graph_mem : graphAut K I∈normalizer (ambientInclusion K I w) := by
  have h := mem_normalizer K I w 1 (graphAut K I)
    (preserves_graph_one K I w) (preserves_graph_one K I w)
  rw [inclusion_one] at h
  exact h

theorem preserves_reindex_one (e : Equiv.Perm I)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) :
    Preserves K I w 1 (SpecialLinearPolynomialSchemeR8.reindex K I e) := by
  intro A f
  rw [←Category.assoc,SpecialLinearPolynomialSchemeR8.reindex_point,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point]
  simp only [GeneralLinearInnerSchemeR7.baseMatrix,map_one,conjugation_one,
    MulEquiv.refl_symm,MulEquiv.refl_apply]
  exact SpecialLinearLeviPolynomialR8.reindex_mem I w A e he _
    (pointEquiv K I w A f).property

theorem reindex_mem (e : Equiv.Perm I)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) :
    innerHom K I (permutationUnit K e)∈normalizer (ambientInclusion K I w) := by
  have hei : ∀i j,w (e⁻¹ i)=w (e⁻¹ j) ↔ w i=w j := by
    intro i j
    change w (e.symm i)=w (e.symm j) ↔ w i=w j
    simpa only [Equiv.apply_symm_apply] using
      (he (e.symm i) (e.symm j)).symm
  have h := mem_normalizer K I w 1 (SpecialLinearPolynomialSchemeR8.reindexIso K I e)
    (preserves_reindex_one K I w e he) (preserves_reindex_one K I w e⁻¹ hei)
  rw [inclusion_one,SpecialLinearStrictSchemeNormalizerR8.reindex_eq_inner] at h
  exact h

theorem inner_mem (g : centralizer I w K) :
    innerHom K I g.val∈normalizer (ambientInclusion K I w) := by
  have hg : (1:GeneralLinearGroup I K)⁻¹*g.val*1∈centralizer I w K := by
    simpa only [inv_one,one_mul,mul_one] using g.property
  have h := SpecialLinearLeviInnerR8.inner_mem_normalizer K I w 1 g.val hg
  rw [inclusion_one] at h
  exact h

theorem conjugated_inner_mem (H : GeneralLinearGroup I K) (g : centralizer I w K) :
    innerHom K I (H*g.val*H⁻¹)∈normalizer
      (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w H) := by
  rw [map_mul,map_mul,map_inv]
  exact SchemeConjugateNormalizerR8.conjugation_mem (ambientInclusion K I w)
    (innerHom K I H) _ (inner_mem K I w g)

theorem conjugated_graph_mem (H : GeneralLinearGroup I K) (D : centralizer I w K)
    (e : Equiv.Perm I) (he : ∀i j,w (e i)=w (e j) ↔ w i=w j) :
    innerHom K I (H*D.val*permutationUnit K e*
      (GeneralLinearCorrectedGraphR6.inverseTranspose I K H)⁻¹)*graphAut K I∈
        normalizer (SpecialLinearConjugateAmbientSchemeR8.inclusion K I w H) := by
  have hd := (normalizer (ambientInclusion K I w)).mul_mem (inner_mem K I w D)
    ((normalizer (ambientInclusion K I w)).mul_mem (reindex_mem K I w e he) (graph_mem K I w))
  have ht := SchemeConjugateNormalizerR8.conjugation_mem (ambientInclusion K I w)
    (innerHom K I H) _ hd
  have hEq : innerHom K I H*(innerHom K I D.val*
      (innerHom K I (permutationUnit K e)*graphAut K I))*(innerHom K I H)⁻¹=
      innerHom K I (H*D.val*permutationUnit K e*
        (GeneralLinearCorrectedGraphR6.inverseTranspose I K H)⁻¹)*graphAut K I := by
    calc
      _=(innerHom K I H*innerHom K I D.val*innerHom K I (permutationUnit K e))*
          (graphAut K I*(innerHom K I H)⁻¹) := by group
      _=(innerHom K I H*innerHom K I D.val*innerHom K I (permutationUnit K e))*
          (innerHom K I (GeneralLinearCorrectedGraphR6.inverseTranspose I K H⁻¹)*graphAut K I) := by
        rw [←map_inv,graph_inner]
      _=_ := by simp only [map_mul,map_inv,mul_assoc]
  rw [hEq] at ht
  exact ht

end Feit.SpecialLinearLeviNormalizerR8
