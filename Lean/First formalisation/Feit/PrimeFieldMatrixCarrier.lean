import Feit.FiniteFieldMatrixCarrier
import Mathlib.NumberTheory.Multiplicity

/-! The source's exact choice B=8 at p=3 and B=24 otherwise, and its
actual eight-coordinate special-linear torus/unipotent carrier. This is
the matrix construction preceding the separate E7 central isogeny. -/

noncomputable section
namespace Feit.PrimeFieldMatrixCarrier

def torusOrder (p : ℕ) : ℕ := if p = 3 then 8 else 24

theorem torusOrder_pos (p : ℕ) : 0 < torusOrder p := by
  unfold torusOrder
  split_ifs <;> decide

theorem three_dvd_square_sub_one (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    3 ∣ p ^ 2 - 1 := by
  have hnot : ¬3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h
    · norm_num at h
    · exact hp3 h.symm
  have hm : p % 3 = 1 ∨ p % 3 = 2 := by
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    have hne : p % 3 ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
    omega
  have hs : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hm with hm | hm <;> rw [hm] <;> norm_num
  have hd := Nat.mod_add_div (p ^ 2) 3
  rw [hs] at hd
  exact ⟨p ^ 2 / 3, by omega⟩

theorem torusOrder_dvd (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    torusOrder p ∣ p ^ 2 - 1 := by
  have h8 := Nat.eight_dvd_sq_sub_one_of_odd hodd
  unfold torusOrder
  split_ifs with hp3
  · exact h8
  · exact (show Nat.Coprime 8 3 by decide).mul_dvd_of_dvd_of_dvd h8
      (three_dvd_square_sub_one p hp hp3)

variable (F L : Type*) [Field F] [Field L] [Algebra F L] [Finite F] [Finite L]

/-- All stated matrix order, determinant and scalar-intersection properties
are derived from the actual field sizes and odd primality. -/
theorem exists_carrier (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hF : Nat.card F = p) (hL : Nat.card L = p ^ 2) :
    ∃ D U : Matrix.SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) F,
      orderOf D = torusOrder p ∧ orderOf U = p ∧ Commute D U ∧
      ∀ r s : ℕ, ∀ c : F,
        ((D ^ r * U ^ s : Matrix.SpecialLinearGroup (MatrixNormCarrier.Index (Fin 2)) F) :
          Matrix (MatrixNormCarrier.Index (Fin 2)) (MatrixNormCarrier.Index (Fin 2)) F) = c • 1 →
        c = 1 ∧ torusOrder p ∣ r ∧ p ∣ s :=
  FiniteFieldMatrixCarrier.exists_carrier p hp hF hL (torusOrder p)
    (torusOrder_dvd p hp hodd)

end Feit.PrimeFieldMatrixCarrier
