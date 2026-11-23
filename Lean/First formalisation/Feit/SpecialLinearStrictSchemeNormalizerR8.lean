import Feit.SpecialLinearStrictGeneralLinearSchemeR8
import Feit.SpecialLinearStrictGraphIsoR8
import Feit.SchemeConjugateNormalizerR8
import Feit.SchemeAutomorphismRestrictionR8
import Feit.BlockReversalSchemeTransportR7

/-! Actual inner and weight-reversing graph automorphisms normalize the
represented strict SL subgroup. All squares are over every base algebra.
Transport retains the same ambient conjugating matrix. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearStrictSchemeNormalizerR8
open SchemeAutomorphismNormalizerR8 SpecialLinearInnerGraphSchemeR8
open GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
universe u
variable (K I : Type u) [Field K] [Fintype I] [DecidableEq I] (w : I→ℤ)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup K I (fun _=>0)
local notation "inc" => SpecialLinearStrictAlgebraicR8.inclusion K I w

theorem inclusion_mono : Mono inc := by
  letI := SpecialLinearStrictAlgebraicR8.inclusion_isClosedImmersion K I w
  letI : Mono (inc).hom.hom := Over.mono_of_mono_left _
  exact (Grp.forget (Over (Spec (CommRingCat.of K)))).mono_of_mono_map
    (show Mono (inc).hom.hom from inferInstance)

theorem inner_mem (h : centralizer I w K) : innerHom K I h.val∈normalizer inc :=
  ⟨SpecialLinearStrictGeneralLinearSchemeR8.automorphism K I w h,
    SpecialLinearStrictGeneralLinearSchemeR8.inclusion_square K I w h⟩

theorem reindex_eq_inner (e : Equiv.Perm I) :
    (SpecialLinearPolynomialSchemeR8.reindexIso K I e : CategoryTheory.Aut G)=
      innerHom K I (permutationUnit K e) := by
  apply CategoryTheory.Aut.ext
  apply SpecialLinearNaturalSchemeMapR8.scheme_hom_ext K I
  intro A x
  change SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
    (x ≫ (SpecialLinearPolynomialSchemeR8.reindex K I e).hom.hom)=
      SpecialLinearAmbientSchemeR6.ambientPointEquiv K I A
        (x ≫ (innerHom K I (permutationUnit K e)).hom.hom.hom)
  rw [SpecialLinearPolynomialSchemeR8.reindex_point,SpecialLinearInnerGraphSchemePointsR8.innerHom_point]
  apply SpecialLinearGroup.toGL_injective
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  unfold GeneralLinearInnerSchemeR7.baseMatrix
  rw [BlockReversalSchemeTransportR7.permutation_map]
  apply Units.ext
  exact reindex_eq_conjugation A e _

theorem graph_reindex_eq (e : Equiv.Perm I) :
    (SpecialLinearStrictGraphIsoR8.ambientIso K I true e : CategoryTheory.Aut G)=
      innerHom K I (permutationUnit K e)*graphAut K I := by
  rw [←reindex_eq_inner]
  rfl

theorem mem_of_iso (v : I→ℤ) (hv : v=w)
    (E : SpecialLinearStrictSchemeR6.kernelGroup K I w ≅
      SpecialLinearStrictSchemeR6.kernelGroup K I v)
    (a : CategoryTheory.Aut G)
    (hE : inc ≫ a.hom=E.hom ≫ SpecialLinearStrictAlgebraicR8.inclusion K I v) :
    a∈normalizer inc := by
  subst v
  exact ⟨E,hE⟩

theorem graph_mem (e : Equiv.Perm I) (hw : ∀i,w (e i)=-w i) :
    innerHom K I (permutationUnit K e)*graphAut K I∈normalizer inc := by
  have ht : SpecialLinearStrictPolynomialR8.targetWeight I w true e=w := by
    funext i
    change -w (e.symm i)=w i
    rw [GeneralLinearCorrectedGraphR6.reverse_symm I w e hw,neg_neg]
  have h := mem_of_iso K I w _ ht (SpecialLinearStrictGraphIsoR8.schemeIso K I w true e)
    (SpecialLinearStrictGraphIsoR8.ambientIso K I true e)
    (SpecialLinearStrictGraphIsoR8.inclusion_square K I w true e)
  rw [graph_reindex_eq] at h
  exact h

def conjugateInclusion (H : GeneralLinearGroup I K) :
    SpecialLinearStrictSchemeR6.kernelGroup K I w ⟶ G := inc ≫ (innerHom K I H).hom

theorem conjugateInclusion_mono (H : GeneralLinearGroup I K) :
    Mono (conjugateInclusion K I w H) := by
  letI := inclusion_mono K I w
  unfold conjugateInclusion
  infer_instance

theorem conjugated_inner_mem (H : GeneralLinearGroup I K) (C : centralizer I w K) :
    innerHom K I (H*C.val*H⁻¹)∈normalizer (conjugateInclusion K I w H) := by
  rw [map_mul,map_mul,map_inv]
  exact SchemeConjugateNormalizerR8.conjugation_mem inc (innerHom K I H) _ (inner_mem K I w C)

theorem conjugated_graph_mem (H : GeneralLinearGroup I K) (D : centralizer I w K)
    (e : Equiv.Perm I) (hw : ∀i,w (e i)=-w i) :
    innerHom K I (H*D.val*permutationUnit K e*(GeneralLinearCorrectedGraphR6.inverseTranspose I K H)⁻¹)*
      graphAut K I∈normalizer (conjugateInclusion K I w H) := by
  have hd := (normalizer inc).mul_mem (inner_mem K I w D) (graph_mem K I w e hw)
  have ht := SchemeConjugateNormalizerR8.conjugation_mem inc (innerHom K I H) _ hd
  have he : innerHom K I H*(innerHom K I D.val*(innerHom K I (permutationUnit K e)*graphAut K I))*(innerHom K I H)⁻¹=
      innerHom K I (H*D.val*permutationUnit K e*(GeneralLinearCorrectedGraphR6.inverseTranspose I K H)⁻¹)*graphAut K I := by
    calc
      _=(innerHom K I H*innerHom K I D.val*innerHom K I (permutationUnit K e))*
          (graphAut K I*(innerHom K I H)⁻¹) := by group
      _=(innerHom K I H*innerHom K I D.val*innerHom K I (permutationUnit K e))*
          (innerHom K I (GeneralLinearCorrectedGraphR6.inverseTranspose I K H⁻¹)*graphAut K I) := by
        rw [←map_inv,graph_inner]
      _=_ := by simp only [map_mul,map_inv,mul_assoc]
  rw [he] at ht
  exact ht

end Feit.SpecialLinearStrictSchemeNormalizerR8
