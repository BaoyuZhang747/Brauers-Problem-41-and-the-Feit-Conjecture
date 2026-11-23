import Feit.E8OddInertiaOriginalCasesR51
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-! The remaining finite arithmetic in the original E8 isolated argument.
The same semisimple parameter has order m coprime to the characteristic p.
These lemmas select the already established split, inverted, or order-five
branch; they do not provide a parameter, character, source input or relation.
The order-three case reuses its accepted original residue theorem. -/
set_option Elab.async false
namespace Feit.E8IsolatedOriginalResidueRoutingR52

theorem original_small_unit_residues (p m : ℕ)
    (hm : m = 3 ∨ m = 4 ∨ m = 6) (hp : Nat.Coprime p m) :
    p % m = 1 ∨ p % m = m - 1 := by
  have hrem : Nat.Coprime (p % m) m := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hp
  rcases hm with rfl | rfl | rfl
  · have hn : ¬ 3 ∣ p := fun hd =>
      Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3) hd (dvd_refl 3) hp
    exact E8OddInertiaOriginalCasesR51.original_prime_residues p hn
  · have hlt := Nat.mod_lt p (by decide : 0 < 4)
    have hc : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hc with h | h | h | h
    · norm_num [Nat.Coprime, h] at hrem
    · exact Or.inl h
    · norm_num [Nat.Coprime, h] at hrem
    · exact Or.inr h
  · have hlt := Nat.mod_lt p (by decide : 0 < 6)
    have hc : p % 6 = 0 ∨ p % 6 = 1 ∨ p % 6 = 2 ∨ p % 6 = 3 ∨
        p % 6 = 4 ∨ p % 6 = 5 := by omega
    rcases hc with h | h | h | h | h | h
    · norm_num [Nat.Coprime, h] at hrem
    · exact Or.inl h
    · norm_num [Nat.Coprime, h] at hrem
    · norm_num [Nat.Coprime, h] at hrem
    · norm_num [Nat.Coprime, h] at hrem
    · exact Or.inr h

theorem original_five_unit_residues (p : ℕ) (hp : Nat.Coprime p 5) :
    p % 5 = 1 ∨ p % 5 = 4 ∨ p % 5 = 2 ∨ p % 5 = 3 := by
  have hrem : Nat.Coprime (p % 5) 5 := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hp
  have hlt := Nat.mod_lt p (by decide : 0 < 5)
  have hc : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨
      p % 5 = 4 := by omega
  rcases hc with h | h | h | h | h
  · norm_num [Nat.Coprime, h] at hrem
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)

/-- Literal multiplicative order, as required by the accepted order-five
proposition. A numerical residue label is not substituted for this input. -/
theorem original_five_middle_order (p : ℕ) (hp : p % 5 = 2 ∨ p % 5 = 3) :
    orderOf (p : ZMod 5) = 4 := by
  rcases hp with h | h
  · have hx : (p : ZMod 5) = 2 := by
      rw [← ZMod.natCast_mod p 5, h]
      norm_num
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · rw [hx]
      decide
    · rw [hx]
      decide
  · have hx : (p : ZMod 5) = 3 := by
      rw [← ZMod.natCast_mod p 5, h]
      norm_num
    apply orderOf_eq_prime_pow (p := 2) (n := 1)
    · rw [hx]
      decide
    · rw [hx]
      decide

end Feit.E8IsolatedOriginalResidueRoutingR52
