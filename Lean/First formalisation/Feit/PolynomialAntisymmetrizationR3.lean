import Feit.MvPolynomialDifferenceDivisibilityR3
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.Ring.CharZero

/-! Actual alternating sums and integral Vandermonde divisibility, the
cancellation argument of Macdonald III.1 (1.1), printed p.204. -/
noncomputable section
open scoped BigOperators
namespace Feit.PolynomialAntisymmetrizationR3
open MvPolynomial MvPolynomialDifferenceDivisibilityR3
variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

def antisymmetrization (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ e : Equiv.Perm σ, ((Equiv.Perm.sign e : ℤ) : MvPolynomial σ R) * rename e p

theorem rename_antisymmetrization_swap (p : MvPolynomial σ R) (i j : σ) (hij : i ≠ j) :
    rename (Equiv.swap i j) (antisymmetrization p) = -antisymmetrization p := by
  have he := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
    (fun e : Equiv.Perm σ => ((Equiv.Perm.sign e : ℤ) : MvPolynomial σ R) * rename e p)
  have hleft : ∀ e : Equiv.Perm σ, Equiv.mulLeft (Equiv.swap i j) e = Equiv.swap i j * e := fun _ => rfl
  rw [antisymmetrization, map_sum]
  rw [← he]
  simp only [hleft, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij,
    Units.val_mul, Units.val_neg, Units.val_one, neg_mul, one_mul, Int.cast_neg,
    map_mul, map_intCast, rename_rename, Finset.sum_neg_distrib, neg_neg]
  apply Finset.sum_congr rfl
  intro e _
  rfl

theorem collapse_rename_swap (p : MvPolynomial σ R) (i j : σ) :
    collapse i j (rename (Equiv.swap i j) p) = collapse i j p := by
  change rename (collapseIndex i j) (rename (Equiv.swap i j) p) = _
  rw [rename_rename]
  have hfun : collapseIndex i j ∘ Equiv.swap i j = collapseIndex i j := by
    funext k
    by_cases hi : k = i
    · subst k; simp [collapseIndex, Equiv.swap_apply_def]
    · by_cases hj : k = j
      · subst k; simp [collapseIndex, Equiv.swap_apply_def]
      · simp [collapseIndex, Equiv.swap_apply_def, hi, hj]
  rw [hfun]
  rfl

variable [IsDomain R] [CharZero R]

theorem difference_dvd_of_swap_neg (p : MvPolynomial σ R) (i j : σ)
    (h : rename (Equiv.swap i j) p = -p) : X i - X j ∣ p := by
  rw [difference_dvd_iff]
  have he := congrArg (collapse i j) h
  rw [collapse_rename_swap, map_neg] at he
  apply MvPolynomial.ext
  intro d
  have hc := congrArg (MvPolynomial.coeff d) he
  rw [MvPolynomial.coeff_neg] at hc
  simpa only [MvPolynomial.coeff_zero] using CharZero.eq_neg_self_iff.mp hc

theorem difference_dvd_antisymmetrization (p : MvPolynomial σ R) (i j : σ)
    (hij : i ≠ j) : X i - X j ∣ antisymmetrization p :=
  difference_dvd_of_swap_neg _ i j (rename_antisymmetrization_swap p i j hij)

theorem vandermonde_dvd_antisymmetrization {n : ℕ} (p : MvPolynomial (Fin n) R) :
    (∏ ij ∈ HallLittlewoodFractionR3.pairs n, (X ij.1 - X ij.2)) ∣ antisymmetrization p :=
  differences_product_dvd _ (fun i j hij => difference_dvd_antisymmetrization p i j (ne_of_lt hij))

end Feit.PolynomialAntisymmetrizationR3


