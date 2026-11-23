import Feit.E8CubicOriginalTorusPolynomialsR51
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-! The exact modular cyclotomic criterion used to descend the SAME Weyl
polynomial from q0^u to q0. The prime-to-ell part of each index is retained;
no squarefree-index or absent-ell-power assumption is made. -/
set_option Elab.async false
namespace Feit.E8CubicOriginalTorusDescentR51
open Polynomial

theorem original_cyclotomic_root_order (ell m k : ℕ) [Fact ell.Prime]
    [NeZero (m : ZMod ell)] (x : ZMod ell) :
    (cyclotomic (ell ^ k * m) (ZMod ell)).IsRoot x ↔ orderOf x = m := by
  rw [isRoot_cyclotomic_prime_pow_mul_iff_of_charP,
    IsPrimitiveRoot.iff_orderOf]

theorem original_cyclotomic_power_descent (ell m k u : ℕ) [Fact ell.Prime]
    [NeZero (m : ZMod ell)] (x : ZMod ell)
    (hcop : (orderOf x).Coprime u) :
    (cyclotomic (ell ^ k * m) (ZMod ell)).IsRoot (x ^ u) ↔
      (cyclotomic (ell ^ k * m) (ZMod ell)).IsRoot x := by
  rw [original_cyclotomic_root_order, original_cyclotomic_root_order,
    hcop.orderOf_pow]

end Feit.E8CubicOriginalTorusDescentR51
