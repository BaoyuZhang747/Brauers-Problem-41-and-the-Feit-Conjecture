import Feit.RegularSpecialWordCarrierR8

/-! Entire corrected-word defects remain literal matrix products. Actual
special-left provenance and the proved regular intersection place them in M. -/
noncomputable section
namespace Feit.RegularSpecialWordRelationsR8
open RegularSemilinearExtensionR8 RegularSpecialWordCarrierR8
variable {N G Q : Type*} [Group N] [Group G] [Group Q]
  (j : N→*G) (A : Q→*MulAut G) (B : Q→*MulAut N)
  (hAB : ∀q n,j (B q n)=A q (j n))
  (L : Subgroup G) (U : Subgroup (Extension A))
  (hUL : U⊓(regular A).range=L.map (regular A))
  (a t : Extension A) (ha : a∈U) (ht : t∈U)
  (haN : a∈carrier j A B hAB) (htN : t∈carrier j A B hAB)
local notation "right" => (SemidirectProduct.rightHom : Extension A→*Q)
local notation "M" => Subgroup.map (special j A) (Subgroup.comap j L)

include hAB hUL ht htN in
theorem graph_square (hgraph : (right t)^2=1) : t^2∈M := by
  apply special_defect j A B hAB L U hUL (t^2) (U.pow_mem ht 2)
    ((carrier j A B hAB).pow_mem htN 2)
  simpa only [map_pow] using hgraph

include hAB hUL ha ht haN htN in
theorem commutator (hcomm : Commute (right a) (right t)) : a*t*a⁻¹*t⁻¹∈M := by
  apply special_defect j A B hAB L U hUL (a*t*a⁻¹*t⁻¹)
    (U.mul_mem (U.mul_mem (U.mul_mem ha ht) (U.inv_mem ha)) (U.inv_mem ht))
    ((carrier j A B hAB).mul_mem
      ((carrier j A B hAB).mul_mem ((carrier j A B hAB).mul_mem haN htN)
        ((carrier j A B hAB).inv_mem haN)) ((carrier j A B hAB).inv_mem htN))
  simp only [map_mul,map_inv]
  rw [hcomm.eq]
  group

include hAB hUL ha ht haN htN in
theorem power_defect (r d : ℕ) (hpower : (right a)^r=(right t)^d) : a^r*(t^d)⁻¹∈M := by
  apply special_defect j A B hAB L U hUL (a^r*(t^d)⁻¹)
    (U.mul_mem (U.pow_mem ha r) (U.inv_mem (U.pow_mem ht d)))
    ((carrier j A B hAB).mul_mem ((carrier j A B hAB).pow_mem haN r)
      ((carrier j A B hAB).inv_mem ((carrier j A B hAB).pow_mem htN d)))
  simp only [map_mul,map_inv,map_pow,hpower,mul_inv_cancel]

end Feit.RegularSpecialWordRelationsR8
