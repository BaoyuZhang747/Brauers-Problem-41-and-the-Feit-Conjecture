import Feit.FiniteAdamsProductSupportR6
import Feit.ImportedMvPolynomialExpandR6

/-! Literal Adams substitution scales monomial bounds and preserves the
top coefficient at positive degree. Product consequences use the already
proved actual monomial convolution. No Schur or eta input appears. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteAdamsProductExpandR6
open MvPolynomial FiniteAdamsProductSupportR6
variable {n : ℕ} {R : Type*} [CommSemiring R]

theorem bounded_expand (d : ℕ) {f : MvPolynomial (Fin n) R} {a : Fin n →₀ ℕ}
    (hf : BoundedBy f a) : BoundedBy (MvPolynomial.expand d f) (d • a) := by
  intro u hu
  have hm := (MvPolynomial.support_expand_subset f) (MvPolynomial.mem_support_iff.mpr hu)
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hm
  exact prefixLE_nsmul d (hf v (MvPolynomial.mem_support_iff.mp hv))

variable {O : Type*} [DecidableEq O]

theorem bounded_adams_prod (s : Finset O) (d : O → ℕ)
    (f : O → MvPolynomial (Fin n) R) (a : O → Fin n →₀ ℕ)
    (hf : ∀ o∈s, BoundedBy (f o) (a o)) :
    BoundedBy (∏ o∈s, MvPolynomial.expand (d o) (f o)) (∑ o∈s, d o • a o) :=
  bounded_prod s _ _ (fun o ho => bounded_expand (d o) (hf o ho))

theorem coeff_adams_prod_top (s : Finset O) (d : O → ℕ) (hd : ∀ o∈s, d o≠0)
    (f : O → MvPolynomial (Fin n) R) (a : O → Fin n →₀ ℕ)
    (hf : ∀ o∈s, BoundedBy (f o) (a o)) :
    (∏ o∈s, MvPolynomial.expand (d o) (f o)).coeff (∑ o∈s, d o • a o) =
      ∏ o∈s, (f o).coeff (a o) := by
  rw [coeff_prod_top s _ _ (fun o ho => bounded_expand (d o) (hf o ho))]
  apply Finset.prod_congr rfl
  intro o ho
  exact MvPolynomial.coeff_expand_smul (d o) (hd o ho) (f o) (a o)

theorem coeff_adams_prod_eq_zero (s : Finset O) (d : O → ℕ)
    (f : O → MvPolynomial (Fin n) R) (a : O → Fin n →₀ ℕ)
    (hf : ∀ o∈s, BoundedBy (f o) (a o)) (u : Fin n →₀ ℕ)
    (hu : ¬ PrefixLE u (∑ o∈s, d o • a o)) :
    (∏ o∈s, MvPolynomial.expand (d o) (f o)).coeff u = 0 := by
  by_contra hn
  exact hu (bounded_adams_prod s d f a hf u hn)

end Feit.FiniteAdamsProductExpandR6
