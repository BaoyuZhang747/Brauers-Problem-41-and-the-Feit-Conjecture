import Feit.BlockReversalPairedProjectiveR7
import Feit.ClassicalBlockMonomialActionR7

/-! The literal permutation discrepancy is an element of the actual
rational lower dual group. Primal projective fixedness then gives the
inverse-dual rational conjugacy required by rational-series covariance.
No exact inversion of the acting permutation or conjugacy oracle is used. -/
noncomputable section
open scoped Classical
namespace Feit.ClassicalBlockPairedConjugacyR7
open Matrix MatrixPermutationConjugationR3 BlockReversalPairedProjectiveR7
open BlockReversalProjectiveTransportR7 BlockReversalPermutationErrorR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockMonomialActionR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L)

def errorRational (w r : Equiv.Perm (Fin D.n))
    (hr : r*D.permutation*r⁻¹=D.permutation⁻¹) (hcomm : Commute w D.permutation)
    (hweight : ∀i,D.weight (errorPermutation (Fin D.n) w r i)=D.weight i) :
    rationalDual F L D true :=
  ⟨ProjGenLinGroup.mk (permutationUnit L (errorPermutation (Fin D.n) w r)),by
    change D.projective (ProjGenLinGroup.mk (permutationUnit L (errorPermutation (Fin D.n) w r)))=_
    rw [D.projective_square]
    exact congrArg ProjGenLinGroup.mk
      (paired_error_fixed (Fin D.n) L D.permutation r w hr hcomm D.graph
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L)),
    error_mem_block (Fin D.n) L D.weight w r hweight⟩

theorem errorRational_val (w r : Equiv.Perm (Fin D.n))
    (hr : r*D.permutation*r⁻¹=D.permutation⁻¹) (hcomm : Commute w D.permutation)
    (hweight : ∀i,D.weight (errorPermutation (Fin D.n) w r i)=D.weight i) :
    (errorRational F L D w r hr hcomm hweight).val=
      ProjGenLinGroup.mk (permutationUnit L (errorPermutation (Fin D.n) w r)) := rfl

variable (p : ℕ) (w r : Equiv.Perm (Fin D.n))
  (hw : ∀i j,D.weight (w i)=D.weight (w j) ↔D.weight i=D.weight j)
  (hcomm : Commute w D.permutation)
  (hr : r*D.permutation*r⁻¹=D.permutation⁻¹)
  (hweight : ∀i,D.weight (errorPermutation (Fin D.n) w r i)=D.weight i)
  (b : Bool) (f : L ≃+* L) (k : ℕ) (hf : ∀z:L,f z=z^(p^k))

theorem forward_conjugate (s0 : PGL L D.n) (s : rationalDual F L D true)
    (hs : s.val=projective (Fin D.n) L r s0)
    (hfixed : ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w b f s0=s0) :
    errorRational F L D w r hr hcomm hweight*s*(errorRational F L D w r hr hcomm hweight)⁻¹=
      (pairedAction L F p D w hw hcomm b f k hf).dualAction true s := by
  apply Subtype.ext
  change ProjGenLinGroup.mk (permutationUnit L (errorPermutation (Fin D.n) w r))*s.val*
      (ProjGenLinGroup.mk (permutationUnit L (errorPermutation (Fin D.n) w r)))⁻¹=
        ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w.symm b f s.val
  rw [hs]
  exact conjugate_of_fixed (Fin D.n) L w r b f s0 hfixed

include hr hweight in
theorem inverse_dual_conjugate (s0 : PGL L D.n) (s : rationalDual F L D true)
    (hs : s.val=projective (Fin D.n) L r s0)
    (hfixed : ProjectiveMatrixFrobeniusR7.action (Fin D.n) L w b f s0=s0) :
    ∃x : rationalDual F L D true,x*s*x⁻¹=
      ((pairedAction L F p D w hw hcomm b f k hf).dualAction true).symm s := by
  let A := (pairedAction L F p D w hw hcomm b f k hf).dualAction true
  let c := errorRational F L D w r hr hcomm hweight
  have hc : c*s*c⁻¹=A s :=
    forward_conjugate F L D p w r hw hcomm hr hweight b f k hf s0 s hs hfixed
  refine ⟨A.symm c⁻¹,?_⟩
  change A.symm c⁻¹*s*(A.symm c⁻¹)⁻¹=A.symm s
  apply A.injective
  simp only [map_mul,map_inv,MulEquiv.apply_symm_apply]
  rw [←hc]
  group

end Feit.ClassicalBlockPairedConjugacyR7
