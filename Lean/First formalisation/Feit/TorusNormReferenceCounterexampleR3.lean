import Feit.ScalarTorusNormR3
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! A concrete counterexample to the norm formula printed in Thiem--Vinroot
(2007), p.710/PDF4. At q=2, m=4, r=2, omitting the factor r in the Frobenius
exponents gives x*F(x), which need not lie in T_2. The actual norm already
constructed in FiniteTorusNormR3 is x*F^2(x), which does lie there.

The ambient field here is the actual algebraic closure of ZMod 2; F is the
existing inverse-square Frobenius. A primitive fifteenth root constructs a
genuine counterexample. This is a reference erratum, not a manuscript
completion or an assumed replacement norm. -/

noncomputable section
namespace Feit.TorusNormReferenceCounterexampleR3
open FiniteTorusNormR3 FiniteTorusCharacterFourierR3
open FiniteUnitaryEigenKernelProfilesR3 FiniteFrobeniusPowerTransformR3

abbrev Closure := AlgebraicClosure (ZMod 2)

def frobenius : MulAut Closureˣ := inverseFrobenius (ZMod 2) Closure

theorem frobenius_apply (x : Closureˣ) : frobenius x = x ^ (-2 : ℤ) := by
  simpa only [frobenius, Nat.card_eq_fintype_card, ZMod.card, Nat.cast_ofNat] using
    unitary_apply (ZMod 2) Closure x

theorem mem_torus_two_iff (x : Closureˣ) : x ∈ fixedTorus frobenius 2 ↔ x ^ 3 = 1 := by
  change Function.IsPeriodicPt (inverseFrobenius (ZMod 2) Closure) 2 x ↔ _
  have h := unitary_periodic_iff (ZMod 2) Closure 2 x
  norm_num [Nat.card_eq_fintype_card] at h
  exact h

theorem mem_torus_four_iff (x : Closureˣ) : x ∈ fixedTorus frobenius 4 ↔ x ^ 15 = 1 := by
  change Function.IsPeriodicPt (inverseFrobenius (ZMod 2) Closure) 4 x ↔ _
  have h := unitary_periodic_iff (ZMod 2) Closure 4 x
  norm_num [Nat.card_eq_fintype_card] at h
  exact h

/-- The printed expression at m/r=2, without the necessary stride r. -/
def printedProduct (x : Closureˣ) : Closureˣ := normProduct frobenius 2 x

theorem printedProduct_eq_inv (x : Closureˣ) : printedProduct x = x⁻¹ := by
  simp only [printedProduct, normProduct_succ, normProduct_zero, pow_zero,
    MulAut.one_apply, one_mul, pow_one]
  rw [frobenius_apply]
  group

theorem order_fifteen_mem_torus_four (x : Closureˣ) (hx : orderOf x = 15) :
    x ∈ fixedTorus frobenius 4 := by
  apply (mem_torus_four_iff x).mpr
  rw [← hx]
  exact pow_orderOf_eq_one x

theorem printedProduct_not_mem_torus_two (x : Closureˣ) (hx : orderOf x = 15) :
    printedProduct x ∉ fixedTorus frobenius 2 := by
  rw [printedProduct_eq_inv, mem_torus_two_iff]
  intro h
  have h3 : x ^ 3 = 1 := by simpa only [inv_pow, inv_eq_one] using h
  have hd := orderOf_dvd_of_pow_eq_one h3
  rw [hx] at hd
  norm_num at hd

/-- The existing actual norm, with stride r=2, has exponent 1+4=5. -/
theorem corrected_norm_value (x : fixedTorus frobenius 4) :
    (norm frobenius 2 2 x).val = x.val ^ 5 := by
  have h := ScalarTorusNormR3.unitary_norm_val (ZMod 2) Closure 2 2 x
  norm_num [Nat.card_eq_fintype_card, Finset.sum_range_succ] at h
  exact h

theorem corrected_norm_mem (x : fixedTorus frobenius 4) :
    x.val ^ 5 ∈ fixedTorus frobenius 2 := by
  rw [← corrected_norm_value]
  exact (norm frobenius 2 2 x).property

/-- Existence is proved in the actual characteristic-two closure. -/
theorem exists_order_fifteen : ∃ x : Closureˣ, orderOf x = 15 := by
  letI : NeZero (15 : ZMod 2) := ⟨by decide⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Closure 15
  exact ⟨(hz.isUnit (by decide)).unit, (hz.isUnit_unit (by decide)).eq_orderOf.symm⟩

/-- A genuine element in T_4 disproves the printed codomain T_2, while
the corrected actual norm both has the stated value and lies in T_2. -/
theorem concrete_counterexample :
    ∃ x : fixedTorus frobenius 4, orderOf x.val = 15 ∧
      printedProduct x.val = x.val⁻¹ ∧
      printedProduct x.val ∉ fixedTorus frobenius 2 ∧
      (norm frobenius 2 2 x).val = x.val ^ 5 ∧
      x.val ^ 5 ∈ fixedTorus frobenius 2 := by
  obtain ⟨x, hx⟩ := exists_order_fifteen
  let y : fixedTorus frobenius 4 := ⟨x, order_fifteen_mem_torus_four x hx⟩
  exact ⟨y, hx, printedProduct_eq_inv x, printedProduct_not_mem_torus_two x hx,
    corrected_norm_value y, corrected_norm_mem y⟩

end Feit.TorusNormReferenceCounterexampleR3
