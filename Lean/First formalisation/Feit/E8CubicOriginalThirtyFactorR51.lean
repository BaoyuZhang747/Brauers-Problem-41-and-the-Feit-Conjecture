import Feit.E8CubicOriginalCyclotomicPrimeDivisorR51
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.NatAbs
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith

/-! Original Step1 rank-eight saturation. This strengthens the earlier
prime-divisor adapter by retaining the actual order of Q modulo ell, then
selects a factor of the SAME Weyl polynomial and derives Phi30 itself.
The characteristic/minimal polynomial is not a source assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalThirtyFactorR51
open Polynomial E8CubicOriginalCyclotomicSubstitutionR51

theorem original_factor_order_relation (e Q ell : ℕ) (he : e ≠ 0)
    (hell : ell.Prime) (horder : orderOf (Q : ZMod ell) = 30)
    (hdiv : ell ∣ cyclotomicNorm e Q) :
    31 ≤ ell ∧ ∃ b : ℕ, e = 30 * ell ^ b := by
  letI : Fact ell.Prime := ⟨hell⟩
  let m : ℕ := ordCompl[ell] e
  let b : ℕ := e.factorization ell
  have hm : 0 < m := Nat.ordCompl_pos ell he
  have hpm : ¬ell ∣ m := Nat.not_dvd_ordCompl hell he
  letI : NeZero (m : ZMod ell) :=
    ⟨fun h => hpm ((ZMod.natCast_eq_zero_iff m ell).mp h)⟩
  have hz : (((cyclotomic e ℤ).eval (Q : ℤ) : ℤ) : ZMod ell) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ ell).mpr (Int.natCast_dvd.mpr hdiv)
  have heval := eval_natCast_map (Int.castRingHom (ZMod ell)) (cyclotomic e ℤ) Q
  have hroot : (cyclotomic e (ZMod ell)).IsRoot (Q : ZMod ell) := by
    simpa only [Polynomial.IsRoot, map_cyclotomic_int] using heval.trans hz
  have hfactor : ell ^ b * m = e := Nat.ordProj_mul_ordCompl_eq_self e ell
  have hroot' : (cyclotomic (ell ^ b * m) (ZMod ell)).IsRoot (Q : ZMod ell) := by
    simpa only [hfactor] using hroot
  have hprimitive : IsPrimitiveRoot (Q : ZMod ell) m :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot'
  have hm30 : m = 30 := hprimitive.eq_orderOf.trans horder
  have h30 : 30 ∣ ell - 1 := by
    rw [← hm30]
    exact hprimitive.dvd_of_pow_eq_one (ell - 1)
      (ZMod.pow_card_sub_one_eq_one (hprimitive.ne_zero hm.ne'))
  have hbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hell.one_lt) h30
  refine ⟨by omega, b, ?_⟩
  simpa only [hm30, Nat.mul_comm] using hfactor.symm

theorem original_rank_eight_index (ell b : ℕ) (hell : ell.Prime)
    (hell31 : 31 ≤ ell) (hdegree : (30 * ell ^ b).totient ≤ 8) : b = 0 := by
  by_contra hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb
  have hnot : ¬ell ∣ 30 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hcop : Nat.Coprime 30 ell := (hell.coprime_iff_not_dvd.mpr hnot).symm
  rw [Nat.totient_mul (hcop.pow_right _), Nat.totient_prime_pow_succ hell,
    show Nat.totient 30 = 8 by decide] at hdegree
  have hpow : 0 < ell ^ k := pow_pos hell.pos _
  have hsub : 30 ≤ ell - 1 := by omega
  nlinarith

/-- The finite-order rational Weyl dictionary supplies only its actual
cyclotomic factorization. Prime divisibility and rank eight select Phi30. -/
theorem original_integer_weyl_polynomial
    (P : Polynomial ℤ) (hmonic : P.Monic) (hrank : P.natDegree ≤ 8)
    {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ s, e i ≠ 0) (hfactor : P = ∏ i ∈ s, cyclotomic (e i) ℤ)
    (Q ell : ℕ) (hell : ell.Prime) (horder : orderOf (Q : ZMod ell) = 30)
    (hdiv : ell ∣ (P.eval (Q : ℤ)).natAbs) : P = cyclotomic 30 ℤ := by
  have hnorm : (P.eval (Q : ℤ)).natAbs = ∏ i ∈ s, cyclotomicNorm (e i) Q := by
    rw [hfactor, eval_prod]
    exact map_prod Int.natAbsHom _ _
  rw [hnorm] at hdiv
  obtain ⟨i, hi, hdi⟩ := (hell.prime.dvd_finsetProd_iff
    (fun i => cyclotomicNorm (e i) Q)).mp hdiv
  have hdvd : cyclotomic (e i) ℤ ∣ P := by
    rw [hfactor]
    exact Finset.dvd_prod_of_mem _ hi
  have hdegree : (e i).totient ≤ 8 := by
    rw [← natDegree_cyclotomic (e i) ℤ]
    exact (natDegree_le_of_dvd hdvd hmonic.ne_zero).trans hrank
  obtain ⟨hell31, b, heb⟩ := original_factor_order_relation (e i) Q ell (he i hi)
    hell horder hdi
  rw [heb] at hdegree
  have hb := original_rank_eight_index ell b hell hell31 hdegree
  have hei : e i = 30 := by simpa only [hb, pow_zero, mul_one] using heb
  rw [hei] at hdvd
  apply eq_of_monic_of_dvd_of_natDegree_le (cyclotomic.monic 30 ℤ) hmonic hdvd
  simpa only [natDegree_cyclotomic, show Nat.totient 30 = 8 by decide] using hrank

/-- Cayley--Hamilton and irreducibility identify the same operator's
minimal polynomial after its characteristic polynomial has been derived. -/
theorem original_minpoly_from_integer_weyl_polynomial
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] [Nontrivial V]
    (w : V →ₗ[ℚ] V) (P : Polynomial ℤ)
    (hchar : w.charpoly = P.map (Int.castRingHom ℚ))
    (hP : P = cyclotomic 30 ℤ) :
    w.charpoly = cyclotomic 30 ℚ ∧ minpoly ℚ w = cyclotomic 30 ℚ := by
  have hc : w.charpoly = cyclotomic 30 ℚ := by
    simpa only [hP, map_cyclotomic_int] using hchar
  have hirr := cyclotomic.irreducible_rat (show 0 < 30 by decide)
  have hd : minpoly ℚ w ∣ cyclotomic 30 ℚ := by
    rw [← hc]
    exact w.minpoly_dvd_charpoly
  have hassoc := (hirr.dvd_iff.mp hd).resolve_left (minpoly.not_isUnit ℚ w)
  refine ⟨hc, ?_⟩
  exact (eq_of_monic_of_associated (cyclotomic.monic 30 ℚ)
    (minpoly.monic w.isIntegral) hassoc).symm

end Feit.E8CubicOriginalThirtyFactorR51
