import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The original faithful form has q=p^f with f odd. The geometric sum
is odd, so the two-part of q-1 equals the two-part of p-1. The SAME
primitive scalar and its injective scalar inclusion then give the exact
form parameters used by the retained all45 census. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalOddFieldFormsR50

private theorem geom_sum_mod_two (p f : ℕ) (hp : Odd p) :
    (∑ i ∈ Finset.range f, p^i)%2=f%2 := by
  have hpmod := Nat.odd_iff.mp hp
  induction f with
  | zero => simp
  | succ f ih =>
    have hpow : p^f%2=1 := Nat.odd_iff.mp hp.pow
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
    omega

theorem odd_power_two_factorization (p f : ℕ) (hp : 1<p)
    (hpOdd : Odd p) (hf : Odd f) :
    (p^f-1).factorization 2=(p-1).factorization 2 := by
  have hsmod : (∑ i ∈ Finset.range f, p^i)%2=1 :=
    (geom_sum_mod_two p f hpOdd).trans (Nat.odd_iff.mp hf)
  have hs : Odd (∑ i ∈ Finset.range f, p^i) := Nat.odd_iff.mpr hsmod
  have hsnot : ¬2∣(∑ i ∈ Finset.range f, p^i) := by omega
  rw [← geom_sum_mul_of_one_le hp.le f,
    Nat.factorization_mul hs.pos.ne' (Nat.sub_ne_zero_of_lt hp)]
  simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hsnot, zero_add]

/-- The exact v,m parameters, with v=r-1, from the same finite-field
cardinality and the same injectively included primitive scalar. -/
theorem original_form_parameters {K A : Type*} [Field K] [Group A]
    (p f r cardinality : ℕ) (hp : 1<p) (hpOdd : Odd p) (hf : Odd f)
    (hr : r=(p-1).factorization 2) (hcard : cardinality=p^f-1)
    (scalar : Kˣ →* A) (hscalar : Function.Injective scalar)
    (t : Kˣ) (ht : IsPrimitiveRoot (t : K) (2^(r+1)))
    (T : A) (hT : T=scalar t) :
    ∃ v m : ℕ, Odd m ∧ cardinality=2^(v+1)*m ∧ orderOf T=2^(v+2) := by
  have htwo : 2∣p-1 := by
    have := Nat.odd_iff.mp hpOdd
    omega
  have hrpos : 0<r := by
    rw [hr]
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.sub_ne_zero_of_lt hp) htwo
  have hval : (p^f-1).factorization 2=r :=
    (odd_power_two_factorization p f hp hpOdd hf).trans hr.symm
  have hq : p^f-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow' hp hf.pos.ne')
  let m : ℕ := (p^f-1)/(2^r)
  have hmnot : ¬2∣m := by
    dsimp [m]
    rw [← hval]
    exact Nat.not_dvd_ordCompl Nat.prime_two hq
  have hm : Odd m := Nat.not_even_iff_odd.mp (fun he => hmnot he.two_dvd)
  have hproduct : 2^r*m=p^f-1 := by
    dsimp [m]
    rw [← hval]
    exact Nat.ordProj_mul_ordCompl_eq_self (p^f-1) 2
  have horder : orderOf T=2^(r+1) := by
    rw [hT, orderOf_injective scalar hscalar]
    exact (IsPrimitiveRoot.coe_units_iff.mp ht).eq_orderOf.symm
  refine ⟨r-1,m,hm,?_,?_⟩
  · rw [show r-1+1=r by omega, hcard]
    exact hproduct.symm
  · rw [show r-1+2=r+1 by omega]
    exact horder

set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalOddFieldFormsR50.odd_power_two_factorization
set_option pp.maxSteps 20000 in
#check _root_.Feit.E7OrderSixOriginalOddFieldFormsR50.original_form_parameters
end Feit.E7OrderSixOriginalOddFieldFormsR50
