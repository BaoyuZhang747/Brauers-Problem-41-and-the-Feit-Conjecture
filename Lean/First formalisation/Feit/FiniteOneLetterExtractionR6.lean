import Feit.FiniteSchurOmegaFieldR6
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Literal one-letter evaluation and its exact monomial coefficient.
The later chosen-factor functional applies this map AFTER Schur transpose;
no equality between raw evaluation and a theta coefficient is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit.FiniteOneLetterExtractionR6
open MvPolynomial

variable (R : Type*) [CommSemiring R] {I : Type*} (v : I)

def oneLetter : MvPolynomial I R →ₐ[R] Polynomial R :=
  (uniqueAlgEquiv R Unit).toAlgHom.comp
    (killCompl (show Function.Injective (fun _ : Unit => v) from fun _ _ _ => Subsingleton.elim _ _))

theorem oneLetter_coeff (p : MvPolynomial I R) (d : ℕ) :
    (oneLetter R v p).coeff d = p.coeff (Finsupp.single v d) := by
  change ((uniqueAlgEquiv R Unit)
    ((killCompl (show Function.Injective (fun _ : Unit => v) from fun _ _ _ => Subsingleton.elim _ _)) p)).coeff d = _
  rw [coeff_uniqueAlgEquiv, coeff_killCompl, Finsupp.mapDomain_single]

theorem oneLetter_C (c : R) : oneLetter R v (C c) = Polynomial.C c := by
  simp [oneLetter]

theorem oneLetter_X (i : I) :
    oneLetter R v (X i) = if i=v then Polynomial.X else 0 := by
  by_cases hi : i=v
  · subst i
    have hk := killCompl_rename_app
      (show Function.Injective (fun _ : Unit => v) from fun _ _ _ => Subsingleton.elim _ _)
      (X () : MvPolynomial Unit R)
    rw [rename_X] at hk
    change (uniqueAlgEquiv R Unit) ((killCompl _) (X v)) = _
    rw [hk]
    simp
  · simp [oneLetter, killCompl, hi]

theorem oneLetter_eq_eval : (oneLetter R v).toRingHom =
    eval₂Hom Polynomial.C (fun i => if i=v then Polynomial.X else 0) := by
  apply ringHom_ext
  · intro c
    change (oneLetter R v) (C c) = (eval₂Hom Polynomial.C (fun i => if i=v then Polynomial.X else 0)) (C c)
    rw [eval₂Hom_C]
    exact oneLetter_C R v c
  · intro i
    change (oneLetter R v) (X i) = (eval₂Hom Polynomial.C (fun i => if i=v then Polynomial.X else 0)) (X i)
    rw [eval₂Hom_X']
    exact oneLetter_X R v i

theorem oneLetter_psum [Fintype I] (j : ℕ) (hj : 0 < j) :
    oneLetter R v (psum I R j) = Polynomial.X^j := by
  rw [psum, map_sum, Finset.sum_eq_single v]
  · rw [map_pow, oneLetter_X, if_pos rfl]
  · intro i _ hi
    rw [map_pow, oneLetter_X, if_neg hi, zero_pow (Nat.ne_of_gt hj)]
  · simp

end Feit.FiniteOneLetterExtractionR6
