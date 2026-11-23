import Feit.BlockReversalPairedProjectiveR7
import Feit.SourceStandardFrobeniusIndexR7

/-! Reindexing transports the actual reversal, commuting generator and
pointwise-weight discrepancy. No return permutation is discarded. -/
noncomputable section
namespace Feit.PairedPermutationReindexR7
open SourceStandardFrobeniusIndexR7 BlockReversalPairedProjectiveR7

variable {I J : Type*} (a : I ≃ J)

theorem transfer_mul (u v : Equiv.Perm I) :
    transfer a (u*v)=transfer a u*transfer a v := by
  apply Equiv.ext
  intro j
  change a (u (v (a.symm j)))=a (u (a.symm (a (v (a.symm j)))))
  rw [Equiv.symm_apply_apply]

theorem transfer_inv (u : Equiv.Perm I) :
    transfer a u⁻¹=(transfer a u)⁻¹ := rfl

theorem transfer_conjugates (r e : Equiv.Perm I) (hr : r*e*r⁻¹=e⁻¹) :
    transfer a r*transfer a e*(transfer a r)⁻¹=(transfer a e)⁻¹ := by
  have h := congrArg (transfer a) hr
  simpa only [transfer_mul,transfer_inv] using h

theorem transfer_commute (u e : Equiv.Perm I) (hu : Commute u e) :
    Commute (transfer a u) (transfer a e) := by
  have h := congrArg (transfer a) hu.eq
  change transfer a u*transfer a e=transfer a e*transfer a u
  simpa only [transfer_mul] using h

theorem transfer_error_weight (weight : I → ℤ) (u r : Equiv.Perm I)
    (hweight : ∀i,weight (errorPermutation I u r i)=weight i) (j : J) :
    (weight ∘ a.symm) (errorPermutation J (transfer a u) (transfer a r) j)=
      (weight ∘ a.symm) j := by
  have he : errorPermutation J (transfer a u) (transfer a r)=
      transfer a (errorPermutation I u r) := by
    simp only [errorPermutation,transfer_mul,transfer_inv]
  rw [he]
  change weight (a.symm (a (errorPermutation I u r (a.symm j))))=weight (a.symm j)
  rw [Equiv.symm_apply_apply]
  exact hweight (a.symm j)

end Feit.PairedPermutationReindexR7
