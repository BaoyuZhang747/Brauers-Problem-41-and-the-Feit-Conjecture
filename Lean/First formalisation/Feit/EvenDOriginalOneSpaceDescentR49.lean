import Feit.EvenDOriginalAveragedSymmetryR49
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Descend the nonzero original 1-eigenspace through the SAME rational
matrix. Reuse the cached determinant/kernel and determinant-map theorems;
no field-extension or spectral theory is rebuilt. The source application
must still identify this matrix and its scalar extension with the actual
rational and geometric natural representations. -/
noncomputable section
set_option Elab.async false
open scoped Matrix
namespace Feit.EvenDOriginalOneSpaceDescentR49
open EvenDOriginalAveragedSymmetryR49

theorem original_rational_fixed_vector
    {K E I : Type*} [Field K] [Field E] [Fintype I] [DecidableEq I]
    (embedding : K →+* E) (A : Matrix I I K)
    (hgeometric : ∃ v : I → E, v≠0 ∧ embedding.mapMatrix A *ᵥ v=v) :
    ∃ v : I → K, v≠0 ∧ A *ᵥ v=v := by
  obtain ⟨v,hv0,hv⟩ := hgeometric
  have hker : embedding.mapMatrix (A-1) *ᵥ v=0 := by
    rw [map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec,hv,sub_self]
  have hdetE := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hv0,hker⟩
  have hdet : (A-1).det=0 := by
    apply embedding.injective
    rw [map_zero,embedding.map_det]
    exact hdetE
  obtain ⟨w,hw0,hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hw
  exact ⟨w,hw0,sub_eq_zero.mp hw⟩

theorem original_rational_one_space_nontrivial
    {K E I : Type*} [Field K] [CharP K 2] [Field E]
    [Fintype I] [DecidableEq I]
    (embedding : K →+* E) (A : Matrix I I K)
    (s : (I → K) ≃ₗ[K] (I → K))
    (hmatrix : ∀ v : I → K, s v=A *ᵥ v)
    (hgeometric : ∃ v : I → E, v≠0 ∧ embedding.mapMatrix A *ᵥ v=v) :
    Nontrivial (oneSpace s) := by
  obtain ⟨v,hv0,hv⟩ := original_rational_fixed_vector embedding A hgeometric
  have hmem : v∈oneSpace s := (mem_oneSpace s v).mpr ((hmatrix v).trans hv)
  refine ⟨⟨⟨v,hmem⟩,0,?_⟩⟩
  intro he
  exact hv0 (congrArg Subtype.val he)

#check original_rational_fixed_vector
#check original_rational_one_space_nontrivial
end Feit.EvenDOriginalOneSpaceDescentR49
