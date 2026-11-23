import Feit.TorusFourierSupportProjectionR6
import Feit.FiniteGreenNumeratorVectorsR3

/-! Literal restriction of the fixed trivial-dual Green numerator to one
degree-one scalar alphabet. The signed Newton powers and the global unitary
sign are retained; no Schur involution or character comparison is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.FiniteGreenSingleAlphabetR6
open MvPolynomial FiniteGreenAlphabetR3 FiniteNewtonDeterminantR3
open MultialphabetSupportProjectionR6 TorusFourierSupportProjectionR6
open PartitionJordanStringsR3

variable {O : Type*} [Fintype O] [DecidableEq O] (d : O → ℕ) (n : ℕ)
  (hd : ∀ o, 0 < d o) (o₀ : O) (ho₀ : d o₀ = 1)

theorem keep_alphabetPower (o : O) (r : ℕ) (hr : 0 < r) :
    keepVariables ℚ n {o₀} (alphabetPower n o r) =
      if o = o₀ then alphabetPower n o r else 0 := by
  simp only [alphabetPower, map_sum, map_pow, keepVariables_X, Finset.mem_singleton]
  by_cases he : o = o₀
  · simp only [if_pos he]
  · simp only [if_neg he, zero_pow (Nat.ne_of_gt hr), Finset.sum_const_zero]

include hd ho₀

theorem keep_transformedPower (r : ℕ) (hr : 0 < r) :
    keepVariables ℚ n {o₀} (transformedPower d n r) =
      (-1 : ℚ) ^ (r-1) • alphabetPower n o₀ r := by
  rw [transformedPower, map_smul, map_sum]
  congr 1
  rw [Finset.sum_eq_single o₀]
  · simp only [ho₀, one_dvd, if_true, Nat.cast_one, one_smul, Nat.div_one,
      keep_alphabetPower n o₀ o₀ r hr, if_pos rfl]
  · intro o _ hne
    by_cases hdiv : d o ∣ r
    · have hp : 0 < r / d o := Nat.div_pos (Nat.le_of_dvd hr hdiv) (hd o)
      rw [if_pos hdiv, map_smul, keep_alphabetPower n o₀ o _ hp, if_neg hne, smul_zero]
    · rw [if_neg hdiv, map_zero]
  · simp

theorem keep_usualExpression (lam : YoungDiagram) :
    keepVariables ℚ n {o₀} (usualExpression d n lam) =
      diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r) lam.transpose := by
  rw [usualExpression, map_diagramExpression (keepVariables ℚ n {o₀})]
  apply FiniteGreenNumeratorBoundsR3.diagramExpression_congr
  intro r hr _
  exact keep_transformedPower d n hd o₀ ho₀ r hr

theorem keep_unitaryExpression (lam : YoungDiagram) :
    keepVariables ℚ n {o₀} (unitaryExpression d n lam) =
      (-1 : ℚ)^(n/2 + partitionStatistic lam.transpose) •
        diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r) lam.transpose := by
  rw [unitaryExpression, map_smul, keep_usualExpression d n hd o₀ ho₀]

def linearOneVector (lam : PartitionOf n) :
    MultialphabetSymmetricCoordinatesR3.space ℚ d n n :=
  ⟨diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r) lam.val.transpose, by
    have he := keepVector_val ℚ d n n hd {o₀} (FiniteGreenNumeratorVectorsR3.linearVector d n lam)
    rw [FiniteGreenNumeratorVectorsR3.linearVector_val, keep_usualExpression d n hd o₀ ho₀] at he
    rw [← he]
    exact (keepVector ℚ d n n {o₀} (FiniteGreenNumeratorVectorsR3.linearVector d n lam)).property⟩

theorem linearOneVector_eq_keep (lam : PartitionOf n) :
    linearOneVector d n hd o₀ ho₀ lam =
      keepVector ℚ d n n {o₀} (FiniteGreenNumeratorVectorsR3.linearVector d n lam) := by
  apply Subtype.ext
  rw [keepVector_val ℚ d n n hd, FiniteGreenNumeratorVectorsR3.linearVector_val,
    keep_usualExpression d n hd o₀ ho₀]
  rfl

def unitaryOneVector (lam : PartitionOf n) :
    MultialphabetSymmetricCoordinatesR3.space ℚ d n n :=
  ⟨(-1 : ℚ)^(n/2 + partitionStatistic lam.val.transpose) •
      diagramExpression (fun r => (-1 : ℚ)^(r-1) • alphabetPower n o₀ r) lam.val.transpose, by
    have he := keepVector_val ℚ d n n hd {o₀} (FiniteGreenNumeratorVectorsR3.unitaryVector d n lam)
    rw [FiniteGreenNumeratorVectorsR3.unitaryVector_val, keep_unitaryExpression d n hd o₀ ho₀] at he
    rw [← he]
    exact (keepVector ℚ d n n {o₀} (FiniteGreenNumeratorVectorsR3.unitaryVector d n lam)).property⟩

theorem unitaryOneVector_eq_keep (lam : PartitionOf n) :
    unitaryOneVector d n hd o₀ ho₀ lam =
      keepVector ℚ d n n {o₀} (FiniteGreenNumeratorVectorsR3.unitaryVector d n lam) := by
  apply Subtype.ext
  rw [keepVector_val ℚ d n n hd, FiniteGreenNumeratorVectorsR3.unitaryVector_val,
    keep_unitaryExpression d n hd o₀ ho₀]
  rfl

end Feit.FiniteGreenSingleAlphabetR6
