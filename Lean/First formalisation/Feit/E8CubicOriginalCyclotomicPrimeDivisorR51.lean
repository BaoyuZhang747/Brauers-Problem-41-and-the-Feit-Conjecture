import Feit.E8CubicOriginalThirtyPrimeR51
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! Literal integer evaluation to the existing Mathlib cyclotomic root API.
This fills the original depletion's order-relation input without a new axiom. -/
namespace Feit.E8CubicOriginalCyclotomicPrimeDivisorR51

open E8CubicOriginalCyclotomicSubstitutionR51

theorem prime_divisor_order_relation (n Q p : ℕ) (hn : n ≠ 0) (hp : p.Prime)
    (hdiv : p ∣ cyclotomicNorm n Q) :
    ∃ o k : ℕ, o ∣ p - 1 ∧ n = o * p ^ k := by
  letI : Fact p.Prime := ⟨hp⟩
  let m : ℕ := ordCompl[p] n
  let k : ℕ := n.factorization p
  have hm : 0 < m := Nat.ordCompl_pos p hn
  have hpn : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn
  letI : NeZero (m : ZMod p) := ⟨fun h => hpn ((ZMod.natCast_eq_zero_iff m p).mp h)⟩
  have hz : (((Polynomial.cyclotomic n ℤ).eval (Q : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr hdiv)
  have heval := Polynomial.eval_natCast_map (Int.castRingHom (ZMod p))
    (Polynomial.cyclotomic n ℤ) Q
  have hroot : (Polynomial.cyclotomic n (ZMod p)).IsRoot (Q : ZMod p) := by
    simpa only [Polynomial.IsRoot, Polynomial.map_cyclotomic_int] using heval.trans hz
  have hfactor : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hroot' : (Polynomial.cyclotomic (p ^ k * m) (ZMod p)).IsRoot (Q : ZMod p) := by
    simpa only [hfactor] using hroot
  have hprimitive : IsPrimitiveRoot (Q : ZMod p) m :=
    Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot'
  refine ⟨m, k, ?_, ?_⟩
  · exact hprimitive.dvd_of_pow_eq_one (p - 1)
      (ZMod.pow_card_sub_one_eq_one (hprimitive.ne_zero hm.ne'))
  · simpa only [Nat.mul_comm] using hfactor.symm

/-- The original final depletion, with the universal cyclotomic relation now
proved internally. Only the original intervening norm divisibility remains. -/
theorem original_depletion (q₀ r m₀ u₀ : ℕ) (hq₀ : 2 ≤ q₀) (hr : 0 < r)
    (hu₀ : 0 < u₀) (hu₀r : u₀ ∣ r) (hu₀mod : Nat.ModEq 3 u₀ 1)
    (hu₀cop : u₀.Coprime 30) (hm₀ : m₀ ∣ cyclotomicNorm 30 (q₀ ^ u₀)) :
    ∃ u : ℕ, 0 < u ∧ u ∣ r ∧ Nat.ModEq 3 u 1 ∧ u.Coprime 30 ∧
      m₀ ∣ cyclotomicNorm 30 (q₀ ^ u) ∧
      (r / u).Coprime (cyclotomicNorm 30 (q₀ ^ u)) := by
  exact E8CubicOriginalThirtyPrimeR51.original_cyclotomic_depletion
    (fun Q _ p hp hdiv => prime_divisor_order_relation 30 Q p (by decide) hp hdiv)
    q₀ r m₀ u₀ hq₀ hr hu₀ hu₀r hu₀mod hu₀cop hm₀

end Feit.E8CubicOriginalCyclotomicPrimeDivisorR51
