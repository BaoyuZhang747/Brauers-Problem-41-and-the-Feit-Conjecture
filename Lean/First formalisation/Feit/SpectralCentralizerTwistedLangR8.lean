import Feit.SpectralCentralizerWeightsR8
import Feit.ScalarLabelSemilinearMatchingR7
import Feit.SourceOptionalWordMatrixR8

/-! The Frobenius action on the actual GL eigenvalue centralizer differs
from its finite permutation/block action by an explicitly centralizing matrix.
The already proved inner-twist Lang transport removes that matrix. The base
block-cycle Lang premise remains visible for later exact finite-field use. -/
noncomputable section
open scoped Classical
namespace Feit.SpectralCentralizerTwistedLangR8
open Matrix ProjectiveDiagonalCentralizerR6 MatrixPermutationConjugationR3
open StandardUnitaryMatrixActionsR7 WeightCentralizerFrobeniusPowerR6
open WeightCentralizerFixedDeterminantR7 SourceOptionalWordMatrixR8
open SpectralCentralizerWeightsR8 ScalarLabelSemilinearMatchingR7
open InnerTwistFixedCoordinatesR6 LangInnerTwistSurjectivityR6
variable (L I : Type*) [Field L] [Fintype I] [DecidableEq I]
  (lam : I→Lˣ) (b : Bool) (sigma : L≃+*L)
  (p : Equiv.Perm I) (hp : ∀i,lam (p i)=scalarAction L b sigma (lam i))
  (t : GeneralLinearGroup I L)
  (ht : t*matrixAction L sigma b (diagonalUnit L I lam)*t⁻¹=diagonalUnit L I lam)

include hp ht in
theorem discrepancy_mem : t*(permutationUnit L p)⁻¹∈
    GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L := by
  rw [centralizer_eq,Subgroup.mem_centralizer_singleton_iff]
  have hs := permutation_intertwines L I lam sigma b 1 p (by simpa using hp)
  simp only [map_one,one_mul] at hs
  have hc : (t*(permutationUnit L p)⁻¹)*diagonalUnit L I lam*(t*(permutationUnit L p)⁻¹)⁻¹=
      diagonalUnit L I lam := by
    calc
      _=(t*(permutationUnit L p)⁻¹)*(permutationUnit L p*
          matrixAction L sigma b (diagonalUnit L I lam)*(permutationUnit L p)⁻¹)*
          (t*(permutationUnit L p)⁻¹)⁻¹ := by rw [hs]
      _=t*matrixAction L sigma b (diagonalUnit L I lam)*t⁻¹ := by group
      _=diagonalUnit L I lam := ht
  exact (mul_inv_eq_iff_eq_mul).mp hc

def twistedAction : MulAut (GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L) :=
  innerTwist (action I L (weights L I lam) p
    (matching_preserves L I lam (scalarAction L b sigma) p hp) b sigma)
    ⟨t*(permutationUnit L p)⁻¹,discrepancy_mem L I lam b sigma p hp t ht⟩

theorem twistedAction_val
    (x : GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L) :
    (twistedAction L I lam b sigma p hp t ht x).val=
      t*matrixAction L sigma b x.val*t⁻¹ := by
  change (t*(permutationUnit L p)⁻¹)*ambient I L p b sigma x.val*
    (t*(permutationUnit L p)⁻¹)⁻¹=_
  rw [ambient_eq]
  group

include ht in
theorem exists_twisted_solution
    (hLang : Function.Surjective (fun x : GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L =>
      x⁻¹*action I L (weights L I lam) p
        (matching_preserves L I lam (scalarAction L b sigma) p hp) b sigma x))
    (a : GeneralLinearGroup I L) (ha : a∈Subgroup.centralizer {diagonalUnit L I lam}) :
    ∃x : GeneralLinearGroup I L,x∈Subgroup.centralizer {diagonalUnit L I lam} ∧
      x⁻¹*(t*matrixAction L sigma b x*t⁻¹)=a := by
  have ha' : a∈GeneralLinearWeightCentralizerR6.centralizer I (weights L I lam) L := by
    rwa [centralizer_eq]
  obtain ⟨x,hx⟩ := innerTwist_surjective
    (action I L (weights L I lam) p
      (matching_preserves L I lam (scalarAction L b sigma) p hp) b sigma)
    ⟨t*(permutationUnit L p)⁻¹,discrepancy_mem L I lam b sigma p hp t ht⟩ hLang ⟨a,ha'⟩
  refine ⟨x.val,?_,?_⟩
  · exact (le_of_eq (centralizer_eq L I lam)) x.property
  · have h := congrArg Subtype.val hx
    change x.val⁻¹*(twistedAction L I lam b sigma p hp t ht x).val=a at h
    rwa [twistedAction_val] at h

end Feit.SpectralCentralizerTwistedLangR8
