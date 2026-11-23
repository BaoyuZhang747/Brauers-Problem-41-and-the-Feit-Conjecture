import Feit.E8CubicTotientPrimeR51
import Feit.E8CubicUnitCharacterR51

/-! Final original order-thirty contradiction after the actual integral
partition and b(Q)=1 have been derived. The SAME support m, Q and cubic
unit character are retained. No extra cyclic-group structure theory. -/
set_option Elab.async false
namespace Feit.E8CubicOriginalThirtyContradictionR51

theorem original_thirty_exclusion
    (m N Q ell : ℕ) (hm : 1 < m) (hsq : Squarefree m)
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1)
    (hpartition : m * m.totient ∣ 30 * N) (hN : ¬ 3 ∣ N)
    (hell : ell.Prime) (hellm : ell ∣ m)
    (horder : orderOf (Q : ZMod ell) = 30) (hQ : Q.Coprime m)
    {H : Type*} [Group H] (b : (ZMod m)ˣ →* H)
    (hcubic : ∀ x, b x ^ 3 = 1) (hne : ∃ x, b x ≠ 1)
    (hbQ : b (ZMod.unitOfCoprime Q hQ) = 1) : False := by
  obtain ⟨hmp, _hthree, hnine⟩ :=
    E8CubicTotientPrimeR51.original_prime_and_exact_three_part hm hsq hprimes hpartition hN
  have he : ell = m := (Nat.prime_dvd_prime_iff_eq hell hmp).mp hellm
  subst ell
  have hunit : orderOf (ZMod.unitOfCoprime Q hQ) = 30 := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    exact horder
  exact E8CubicUnitCharacterR51.original_prime_unit_character hmp hnine b
    hcubic hne (ZMod.unitOfCoprime Q hQ) hunit hbQ

end Feit.E8CubicOriginalThirtyContradictionR51
