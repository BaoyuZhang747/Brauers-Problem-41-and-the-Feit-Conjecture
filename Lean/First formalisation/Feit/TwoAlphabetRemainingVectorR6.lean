import Feit.TwoAlphabetTensorVectorsR6
import Feit.TwoAlphabetChosenExtractionR6

/-! The coefficient after chosen-factor omega and one-letter extraction is
an actual homogeneous symmetric vector. Its construction uses precisely
the chosen-degree filter on the original formal polynomial support. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwoAlphabetRemainingVectorR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open TwoAlphabetChosenExtractionR6 SupportedSingleAlphabetR6
open FiniteHomogeneousSymmetricR3

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n D N k d : ℕ)
  (P : MvPolynomial (Bool × Fin D) R)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) N)
  (hd : k+d=N)

include hP hd in
theorem remaining_degree (m : Support R D P) (hm : localDegree D m.val true=k) :
    localDegree D m.val false=d := by
  have he := support_total_degree R P hP m.val m.property
  simp only [Fintype.sum_bool] at he
  omega

def localRemaining (m : Support R D P) (hm : localDegree D m.val true=k) :
    space R n d :=
  castSpace n (remaining_degree R D N k d P hP hd m hm)
    (localVector R n D (signs R D) m.val false)

@[simp] theorem localRemaining_val (m : Support R D P)
    (hm : localDegree D m.val true=k) :
    (localRemaining R n D N k d P hP hd m hm).val =
      localMonomial R n D (signs R D) m.val false := by
  simp only [localRemaining, castSpace_val, localVector]

def coefficientVector : space R n d :=
  ∑ m : Support R D P, if hm : localDegree D m.val true=k then
    MvPolynomial.coeff m.val P • localRemaining R n D N k d P hP hd m hm else 0

theorem coefficientVector_val :
    (coefficientVector R n D N k d P hP hd).val =
      (postOmegaLetter R n D P).coeff k := by
  rw [postOmegaLetter_coeff]
  unfold coefficientVector
  rw [Submodule.coe_sum]
  calc
    _ = ∑ m : Support R D P, if localDegree D m.val true=k then
        MvPolynomial.coeff m.val P • localMonomial R n D (signs R D) m.val false else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : localDegree D m.val true=k
      · simp only [dif_pos hm, if_pos hm, Submodule.coe_smul, localRemaining_val]
      · simp only [dif_neg hm, if_neg hm, Submodule.coe_zero]
    _ = _ := Finset.sum_coe_sort P.support (fun m : (Bool × Fin D) →₀ ℕ =>
      if localDegree D m true=k then
        MvPolynomial.coeff m P • localMonomial R n D (signs R D) m false else 0)

theorem map_coefficientVector (f : space R n d →ₗ[R] R) :
    f (coefficientVector R n D N k d P hP hd) =
      ∑ m : Support R D P, if hm : localDegree D m.val true=k then
        MvPolynomial.coeff m.val P * f (localRemaining R n D N k d P hP hd m hm) else 0 := by
  rw [coefficientVector, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : localDegree D m.val true=k
  · simp only [dif_pos hm, map_smul, smul_eq_mul]
  · simp only [dif_neg hm, map_zero]

end Feit.TwoAlphabetRemainingVectorR6
