import Feit.TwoAlphabetTensorVectorsR6

/-! For an actual target degree pattern supported on two distinct degree-one
alphabets, exact pattern selection is equivalent to its chosen degree alone.
The other degree follows from the actual total degree; it is not assumed.
This converts the genuine tensor projection into the one-letter filter. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwoAlphabetPatternFilterR6
open MultialphabetExponentCoordinatesR3 MultialphabetInjectedProductR6
open TwoAlphabetTensorVectorsR6 TwoAlphabetNewtonTensorR6

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (N : ℕ) (j : Bool → O) (hj : Function.Injective j)
  (hwj : ∀ b, w (j b) = 1) (target : Patterns w N)
  (hoff : ∀ o, o ∉ Set.range j → (target.val o).val = 0)

include hj hwj hoff in
theorem target_total : (∑ b : Bool, (target.val (j b)).val) = N := by
  calc
    _ = ∑ b : Bool, w (j b)*(target.val (j b)).val := by simp only [hwj,one_mul]
    _ = ∑ o, w o*(target.val o).val := by
      apply Fintype.sum_of_injective j hj
      · intro o ho
        rw [hoff o ho,mul_zero]
      · intro b
        rfl
    _ = N := target.property

variable (d : Bool → ℕ) (hd : ∀ b, d b ≤ N)
  (htotal : (∑ b, w (j b)*d b) = N)

include hwj hoff in
theorem pattern_eq_iff :
    pattern w N j hj d hd htotal = target ↔ d true = (target.val (j true)).val := by
  constructor
  · intro he
    have hv := congrArg (fun q : Patterns w N => (q.val (j true)).val) he
    change (values N j d hd (j true)).val = _ at hv
    simpa only [values_at N j hj d hd true] using hv
  · intro htrue
    have hs := target_total w N j hj hwj target hoff
    have hdtotal : (∑ b : Bool, d b) = N := by
      simpa only [hwj,one_mul] using htotal
    simp only [Fintype.sum_bool] at hs hdtotal
    have hfalse : d false = (target.val (j false)).val := by omega
    apply Subtype.ext
    funext o
    apply Fin.ext
    change (values N j d hd o).val = (target.val o).val
    by_cases he : o ∈ Set.range j
    · obtain ⟨b,rfl⟩ := he
      rw [values_at N j hj d hd b]
      cases b
      · exact hfalse
      · exact htrue
    · rw [values_off N j d hd o he,hoff o he]

end Feit.TwoAlphabetPatternFilterR6
