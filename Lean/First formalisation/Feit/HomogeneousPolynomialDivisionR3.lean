import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Cancellation of a nonzero homogeneous factor preserves the exact
complementary degree. The coefficient proof uses the actual finite convolution.
-/
noncomputable section
namespace Feit.HomogeneousPolynomialDivisionR3
open MvPolynomial
variable {σ R : Type*} [DecidableEq σ] [CommRing R]

theorem component_mul_of_left_homogeneous {p q : MvPolynomial σ R} {m : ℕ}
    (hp : p.IsHomogeneous m) (n : ℕ) :
    homogeneousComponent (m+n) (p*q) = p * homogeneousComponent n q := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases ha : a.degree = m+n
  · rw [if_pos ha]
    apply Finset.sum_congr rfl
    intro b hb
    rw [coeff_homogeneousComponent]
    by_cases hbp : coeff b.1 p = 0
    · simp [hbp]
    · have hm : b.1.degree = m := by
        by_contra h
        exact hbp (hp.coeff_eq_zero h)
      have hadd := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hb)
      simp only [map_add] at hadd
      have hn : b.2.degree = n := by omega
      rw [if_pos hn]
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    rw [coeff_homogeneousComponent]
    by_cases hbp : coeff b.1 p = 0
    · simp [hbp]
    · have hm : b.1.degree = m := by
        by_contra h
        exact hbp (hp.coeff_eq_zero h)
      have hadd := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hb)
      simp only [map_add] at hadd
      have hn : b.2.degree ≠ n := by omega
      simp [hn]

theorem homogeneous_of_mul [IsDomain R] {p q : MvPolynomial σ R} {m n : ℕ}
    (hp : p.IsHomogeneous m) (hp0 : p ≠ 0) (hpq : (p*q).IsHomogeneous (m+n)) :
    q.IsHomogeneous n := by
  have he := component_mul_of_left_homogeneous hp (q:=q) n
  rw [homogeneousComponent_eq_self hpq] at he
  have hq : q = homogeneousComponent n q := mul_left_cancel₀ hp0 he
  rw [hq]
  exact homogeneousComponent_isHomogeneous n q

end Feit.HomogeneousPolynomialDivisionR3
