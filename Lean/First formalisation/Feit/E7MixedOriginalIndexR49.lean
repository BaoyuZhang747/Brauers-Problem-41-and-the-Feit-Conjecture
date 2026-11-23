import Feit.E7MixedOriginalRootPeriodsR49
import Mathlib.Data.Nat.GCD.Basic

/-! The exact mixed-case B=lcm(24,2(p-1)). These elementary original
arithmetic deductions supply the same finite-field element, lower root
periods, and retained cyclic-norm return theorem. B may be divisible by3;
no earlier coprime-to-centre argument is reused. -/
namespace Feit.E7MixedOriginalIndexR49

def index (p : ℕ) : ℕ := Nat.lcm 24 (2*(p-1))

theorem odd_of_residue (p : ℕ) (hres : p%12=5 ∨ p%12=7) : Odd p := by
  rw [Nat.odd_iff]
  omega

theorem index_positive (p : ℕ) (hp : 1<p) : 0 < index p :=
  Nat.lcm_pos (by decide) (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hp))

theorem twenty_four_dvd (p : ℕ) : 24∣index p := Nat.dvd_lcm_left _ _

theorem eta_period_dvd (p : ℕ) : 2*(p-1)∣index p := Nat.dvd_lcm_right _ _

theorem four_dvd (p : ℕ) : 4∣index p := (by decide : 4∣24).trans (twenty_four_dvd p)

theorem index_coprime (p : ℕ) (hp : p.Prime) (hres : p%12=5 ∨ p%12=7) :
    (index p).Coprime p := by
  have ho := odd_of_residue p hres
  have h8 : Nat.Coprime 8 p := by simpa using ho.coprime_two_left.pow_left 3
  have h3 : Nat.Coprime 3 p :=
    (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (by omega)
  have h24 : Nat.Coprime 24 p := h8.mul_left h3
  have hpred : (p-1).Coprime p :=
    (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)
  exact (h24.mul_left (ho.coprime_two_left.mul_left hpred)).of_dvd_left
    (Nat.lcm_dvd_mul 24 (2*(p-1)))

theorem index_dvd_quadratic (p : ℕ) (hres : p%12=5 ∨ p%12=7) :
    index p∣p^2-1 := by
  have h24 : 24∣p^2-1 := by
    rcases hres with h5|h7
    · have he : p=12*(p/12)+5 := by omega
      have hs : p^2=24*(6*(p/12)^2+5*(p/12)+1)+1 := by
        calc
          p^2 = (12*(p/12)+5)^2 := congrArg (fun n : ℕ => n^2) he
          _ = _ := by ring
      exact ⟨6*(p/12)^2+5*(p/12)+1,by omega⟩
    · have he : p=12*(p/12)+7 := by omega
      have hs : p^2=24*(6*(p/12)^2+7*(p/12)+2)+1 := by
        calc
          p^2 = (12*(p/12)+7)^2 := congrArg (fun n : ℕ => n^2) he
          _ = _ := by ring
      exact ⟨6*(p/12)^2+7*(p/12)+2,by omega⟩
  exact Nat.lcm_dvd h24
    (E7MixedOriginalRootPeriodsR49.even_field_period p 2 (odd_of_residue p hres) (by decide))

#check index_positive
#check four_dvd
#check index_coprime
#check index_dvd_quadratic
end Feit.E7MixedOriginalIndexR49
