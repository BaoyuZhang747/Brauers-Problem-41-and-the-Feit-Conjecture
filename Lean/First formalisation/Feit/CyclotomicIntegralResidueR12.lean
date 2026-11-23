import Feit.CyclotomicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Algebra.CharP.Basic

/-! A prime residue of the integral closure in the actual cyclotomic closure.
No number-field or finite residue-field assumption is required. Maximality
permits the separate local construction `Ideal.Quotient.field Q`. -/
noncomputable section
namespace Feit.CyclotomicIntegralResidueR12

local notation "O" => integralClosure ℤ cyclotomicClosure

theorem exists_prime_residue (ell : ℕ) (hell : ell.Prime) :
    ∃ Q : Ideal O, Q.IsMaximal ∧ Q.LiesOver (Ideal.span {(ell : ℤ)}) ∧
      CharP (O ⧸ Q) ell := by
  letI : Fact ell.Prime := ⟨hell⟩
  let P : Ideal ℤ := Ideal.span {(ell : ℤ)}
  letI : P.IsMaximal := Int.ideal_span_isMaximal_of_prime ell
  obtain ⟨Q, hQ, hQP⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) P
  letI : Q.IsMaximal := hQ
  letI : Q.LiesOver P := hQP
  letI : Nontrivial (O ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ.ne_top
  have hmem : (ell : O) ∈ Q := by
    have hp : (ell : ℤ) ∈ P := Ideal.subset_span (by simp)
    simpa only [map_natCast] using
      (Ideal.mem_of_liesOver Q P (ell : ℤ)).mp hp
  have hz : (ell : O ⧸ Q) = 0 :=
    (map_natCast (Ideal.Quotient.mk Q) ell).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  exact ⟨Q, hQ, hQP, (CharP.charP_iff_prime_eq_zero hell).mpr hz⟩

end Feit.CyclotomicIntegralResidueR12
