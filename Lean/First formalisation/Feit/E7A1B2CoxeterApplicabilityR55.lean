import Feit.HeckePrescribedSplittingInputR28

/-! The three actual relative generators for A1 times B2. Applications
must identify their SAME HC generator matrix with this finite matrix.
This finite check does not assert that original root/HC identification. -/
set_option Elab.async false
namespace Feit.E7A1B2CoxeterApplicabilityR55
open HeckePrescribedSplittingInputR28

def relativeCoxeter : CoxeterMatrix (Fin 3) where
  M := !![1,2,2; 2,1,4; 2,4,1]
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num

theorem relative_off_diagonal :
    ∀ i j : Fin 3, i ≠ j → relativeCoxeter i j = 2 ∨ relativeCoxeter i j = 4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [relativeCoxeter]

theorem original_no_exceptional_components {S : Type*}
    (M : CoxeterMatrix S) (e : S ≃ Fin 3) : NoExceptionalComponents M := by
  constructor
  · rintro ⟨i, _⟩
    have hcard := Fintype.card_le_of_injective (fun a : Fin 7 => e (i a))
      (e.injective.comp i.injective)
    norm_num at hcard
  · rintro ⟨i, _⟩
    have hcard := Fintype.card_le_of_injective (fun a : Fin 8 => e (i a))
      (e.injective.comp i.injective)
    norm_num at hcard

theorem original_parameter_parity {S : Type*}
    (M : CoxeterMatrix S) (a : S → ℕ) (e : S ≃ Fin 3)
    (hM : ∀ i j, M i j = relativeCoxeter (e i) (e j)) :
    G2ParameterParity M a := by
  intro j hj
  have hne : e (j 0) ≠ e (j 1) := by
    intro h
    exact (by decide : (0 : Fin 2) ≠ 1) (j.injective (e.injective h))
  have he := relative_off_diagonal (e (j 0)) (e (j 1)) hne
  have h6 : relativeCoxeter (e (j 0)) (e (j 1)) = 6 := by
    have hG2 : CoxeterMatrix.G₂ (0 : Fin 2) (1 : Fin 2) = 6 := by decide
    exact (hM (j 0) (j 1)).symm.trans ((hj.1 0 1).trans hG2)
  exfalso
  rcases he with h | h <;> omega

end Feit.E7A1B2CoxeterApplicabilityR55
