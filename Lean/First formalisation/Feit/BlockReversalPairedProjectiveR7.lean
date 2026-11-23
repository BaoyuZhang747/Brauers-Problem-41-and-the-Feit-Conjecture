import Feit.BlockReversalPermutationErrorR7
import Feit.BlockReversalProjectiveTransportR7
import Feit.ProjectiveMatrixFrobeniusR7

/-! The actual paired monomial actions on a reflected projective parameter
agree up to the explicit permutation-matrix error. The reflection need not
be involutive or exactly invert the acting permutation. Rationality and
block membership of the error are derived from their literal index laws. -/
noncomputable section
namespace Feit.BlockReversalPairedProjectiveR7
open Matrix MatrixPermutationConjugationR3 WeightCentralizerSemilinearR6
open WeightCentralizerFrobeniusPowerR6 BlockReversalMatrixTransportR7
open BlockReversalProjectiveTransportR7 BlockReversalPermutationErrorR7
open GeneralLinearWeightCentralizerR6

variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

def errorPermutation (w r : Equiv.Perm I) : Equiv.Perm I := w⁻¹*r*w⁻¹*r⁻¹

theorem ambient_intertwines (w r : Equiv.Perm I) (b : Bool) (f : L ≃+* L) :
    ambient I L w⁻¹ b f*reindex I L r=
      reindex I L (errorPermutation I w r)*reindex I L r*ambient I L w b f := by
  have hc := ((optionalGraph_commute I L r b).mul_right
    (reindex_coefficients_commute I L r f)).eq
  have hp : reindex I L w⁻¹*reindex I L r=
      reindex I L (errorPermutation I w r)*reindex I L r*reindex I L w := by
    change reindexHom I L w⁻¹*reindexHom I L r=
      reindexHom I L (errorPermutation I w r)*reindexHom I L r*reindexHom I L w
    rw [←map_mul,←map_mul,←map_mul]
    congr 1
    unfold errorPermutation
    group
  unfold ambient
  calc
    _=reindex I L w⁻¹*(optionalGraph I L b*MatrixGraphFrobeniusR3.coefficients f*reindex I L r) := by group
    _=reindex I L w⁻¹*(reindex I L r*(optionalGraph I L b*MatrixGraphFrobeniusR3.coefficients f)) := by rw [←hc]
    _=(reindex I L w⁻¹*reindex I L r)*optionalGraph I L b*MatrixGraphFrobeniusR3.coefficients f := by group
    _=(reindex I L (errorPermutation I w r)*reindex I L r*reindex I L w)*
        optionalGraph I L b*MatrixGraphFrobeniusR3.coefficients f := by rw [hp]
    _=_ := by group

theorem projective_reindex (r : Equiv.Perm I) :
    ProjectiveMatrixFrobeniusR7.automorphismHom I L (reindex I L r)=projective I L r := by
  apply MulEquiv.ext
  intro x
  obtain ⟨g,rfl⟩ := ProjGenLinGroup.mk_surjective x
  exact (ProjectiveMatrixFrobeniusR7.automorphismHom_mk I L _ g).trans
    (projective_mk I L r g).symm

theorem projective_intertwines (w r : Equiv.Perm I) (b : Bool) (f : L ≃+* L) :
    ProjectiveMatrixFrobeniusR7.action I L w⁻¹ b f*projective I L r=
      projective I L (errorPermutation I w r)*projective I L r*
        ProjectiveMatrixFrobeniusR7.action I L w b f := by
  have h := congrArg (ProjectiveMatrixFrobeniusR7.automorphismHom I L)
    (ambient_intertwines I L w r b f)
  simpa only [map_mul,projective_reindex,ProjectiveMatrixFrobeniusR7.action] using h

theorem projective_square (w r : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (s : ProjGenLinGroup I L) :
    ProjectiveMatrixFrobeniusR7.action I L w⁻¹ b f (projective I L r s)=
      projective I L (errorPermutation I w r)
        (projective I L r (ProjectiveMatrixFrobeniusR7.action I L w b f s)) :=
  congrArg (fun a : MulAut (ProjGenLinGroup I L)=>a s)
    (projective_intertwines I L w r b f)

theorem conjugate_of_fixed (w r : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (s : ProjGenLinGroup I L) (hs : ProjectiveMatrixFrobeniusR7.action I L w b f s=s) :
    ProjGenLinGroup.mk (permutationUnit L (errorPermutation I w r))*projective I L r s*
      (ProjGenLinGroup.mk (permutationUnit L (errorPermutation I w r)))⁻¹=
        ProjectiveMatrixFrobeniusR7.action I L w⁻¹ b f (projective I L r s) := by
  rw [projective_square,hs]
  rfl

theorem error_fixed (e w r : Equiv.Perm I) (hr : r*e*r⁻¹=e⁻¹)
    (hw : Commute w e) (b : Bool) (f : L ≃+* L) :
    ProjectiveMatrixFrobeniusR7.action I L e⁻¹ b f
      (ProjGenLinGroup.mk (permutationUnit L (errorPermutation I w r)))=
      ProjGenLinGroup.mk (permutationUnit L (errorPermutation I w r)) := by
  rw [ProjectiveMatrixFrobeniusR7.action_mk]
  exact congrArg ProjGenLinGroup.mk (paired_error_fixed I L e r w hr hw b f)

theorem error_mem_block (weight : I→ℤ) (w r : Equiv.Perm I)
    (hw : ∀i,weight (errorPermutation I w r i)=weight i) :
    ProjGenLinGroup.mk (permutationUnit L (errorPermutation I w r))∈
      (centralizer I weight L).map ProjGenLinGroup.mk :=
  ⟨_,permutation_mem_block I L weight (errorPermutation I w r) hw,rfl⟩

end Feit.BlockReversalPairedProjectiveR7
