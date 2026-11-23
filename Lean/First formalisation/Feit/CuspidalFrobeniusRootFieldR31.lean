import Feit.CarterCuspidalLocalCorollaryR29

/-! The explicit field-membership clause of the revised cuspidal corollary.
The original application takes L to be the character field of lambda, b to be
its full Frobenius scalar and r to be the positive p^(k/2) already in K. -/
namespace Feit.CuspidalFrobeniusRootFieldR31

set_option Elab.async false

theorem frobenius_root_mem
    (L K : IntermediateField ℚ ℂ) (hLK : L ≤ K)
    (b : Lˣ) (r : K) (hr : r ≠ 0) (f : ℕ) (xi : ℂ)
    (hfull : ((b : L) : ℂ) = xi * (r : ℂ) ^ f) : xi ∈ K := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hxieq : xi = ((b : L) : ℂ) / (r : ℂ) ^ f := by
    apply (eq_div_iff (pow_ne_zero f hrC)).2
    exact hfull.symm
  rw [hxieq]
  exact K.div_mem (hLK (b : L).property) (K.pow_mem r.property f)

#check frobenius_root_mem

end Feit.CuspidalFrobeniusRootFieldR31
