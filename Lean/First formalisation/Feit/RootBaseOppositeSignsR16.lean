import Feit.RootBaseSpanSignsR15

/-! Negative proportionality modulo an actual simple-root span reverses
ambient positivity. The proof uses actual signed root coefficients. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.RootBaseOppositeSignsR16
open RootBaseSpanSignsR15

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} (b : P.Base)

theorem isPos_iff_not_of_negative_proportional (J : Finset I) (hJ : J ⊆ b.support)
    (a c : I) (s : ℚ) (hs : s < 0)
    (ha : P.root a ∉ Submodule.span ℚ (P.root '' (J : Set I)))
    (hrel : P.root c - s • P.root a ∈
      Submodule.span ℚ (P.root '' (J : Set I))) : b.IsPos c ↔ ¬ b.IsPos a := by
  obtain ⟨f, hf, hfp, hfn⟩ := exists_signed_expansion b a
  obtain ⟨g, hg, hgp, hgn⟩ := exists_signed_expansion b c
  obtain ⟨i, hi, hiJ, hfi⟩ := exists_nonzero_off_span b J a f hf ha
  have hsum : (∑ j ∈ b.support, (g j - s * f j) • P.root j) =
      P.root c - s • P.root a := by
    simp_rw [sub_smul, mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← hg, ← hf]
  have hcoef : g i = s * f i := by
    apply sub_eq_zero.mp
    apply coefficient_zero_off_span b J hJ (fun j => g j - s * f j) _ i hi hiJ
    rw [hsum]
    exact hrel
  constructor
  · intro hp ha
    have hn := mul_neg_of_neg_of_pos hs (lt_of_le_of_ne (hfp ha i) hfi.symm)
    rw [← hcoef] at hn
    exact (not_lt_of_ge (hgp hp i)) hn
  · intro ha
    by_contra hn
    have hp := mul_pos_of_neg_of_neg hs (lt_of_le_of_ne (hfn ha i) hfi)
    rw [← hcoef] at hp
    exact (not_lt_of_ge (hgn hn i)) hp

end Feit.RootBaseOppositeSignsR16
