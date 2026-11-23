import Feit.InvolutionReducedWordsR17

/-! Reduced-word evaluation invariance from a local braid-prefix diamond.
The diamond is an explicit intermediate premise here; its actual reflection
instance requires the separate rank-two and parabolic-prefix arguments. -/
noncomputable section
namespace Feit.ReducedWordEvaluationR17
open InvolutionWordLengthR17 InvolutionReducedWordsR17

variable {B W V : Type*} [Group W] [Monoid V]
  (s : B → W) (hsq : ∀ i, s i * s i = 1) (t : B → V)

def eval (a : List B) : V := (a.map t).prod

def BraidPrefixDiamond : Prop :=
  ∀ (i j : B) (a b : List B), i ≠ j →
    IsReduced s hsq (i :: a) → IsReduced s hsq (j :: b) →
    wordElement s (i :: a) = wordElement s (j :: b) →
    ∃ u v c : List B,
      wordElement s (i :: a) = wordElement s ((i :: u) ++ c) ∧
      IsReduced s hsq ((i :: u) ++ c) ∧
      wordElement s (j :: b) = wordElement s ((j :: v) ++ c) ∧
      IsReduced s hsq ((j :: v) ++ c) ∧
      eval t (i :: u) = eval t (j :: v)

theorem eval_append (a b : List B) : eval t (a ++ b) = eval t a * eval t b := by
  simp [eval, List.prod_append]

theorem eval_cons (i : B) (a : List B) : eval t (i :: a) = t i * eval t a := by
  simp [eval]

variable (hdiamond : BraidPrefixDiamond s hsq t)

include hdiamond in
theorem eval_eq_of_reduced (a b : List B)
    (ha : IsReduced s hsq a) (hb : IsReduced s hsq b)
    (he : wordElement s a = wordElement s b) : eval t a = eval t b := by
  suffices ∀ n, ∀ a b : List B, a.length = n → IsReduced s hsq a →
      IsReduced s hsq b → wordElement s a = wordElement s b → eval t a = eval t b by
    exact this a.length a b rfl ha hb he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hn ha hb he
    have hab : a.length = b.length := by
      calc
        a.length = length s hsq (wordElement s a) := ha.symm
        _ = length s hsq (wordElement s b) := congrArg (length s hsq) he
        _ = b.length := hb
    cases a with
    | nil =>
      have hbnil : b = [] := List.length_eq_zero_iff.mp hab.symm
      subst b
      rfl
    | cons i a =>
      cases b with
      | nil => simp at hab
      | cons j b =>
        have ha' : IsReduced s hsq a :=
          (reduced_append_parts s hsq [i] a (by simpa using ha)).2.1
        have hb' : IsReduced s hsq b :=
          (reduced_append_parts s hsq [j] b (by simpa using hb)).2.1
        have hna : a.length < n := by simp only [List.length_cons] at hn; omega
        have hnb : b.length < n := by simp only [List.length_cons] at hab hn; omega
        by_cases hij : i = j
        · subst j
          have het : wordElement s a = wordElement s b := by
            apply mul_left_cancel (a := wordElement s [i])
            simpa only [← wordElement_append, List.singleton_append] using he
          have hval := ih a.length hna a b rfl ha' hb' het
          simpa only [eval_cons, hval]
        · obtain ⟨u, v, c, heu, hru, hev, hrv, hbraid⟩ :=
            hdiamond i j a b hij ha hb he
          have huc : IsReduced s hsq (u ++ c) :=
            (reduced_append_parts s hsq [i] (u ++ c) (by simpa using hru)).2.1
          have hvc : IsReduced s hsq (v ++ c) :=
            (reduced_append_parts s hsq [j] (v ++ c) (by simpa using hrv)).2.1
          have heuc : wordElement s a = wordElement s (u ++ c) := by
            apply mul_left_cancel (a := wordElement s [i])
            simpa only [← wordElement_append, List.singleton_append, List.cons_append, List.nil_append] using heu
          have hevc : wordElement s b = wordElement s (v ++ c) := by
            apply mul_left_cancel (a := wordElement s [j])
            simpa only [← wordElement_append, List.singleton_append, List.cons_append, List.nil_append] using hev
          have huval := ih a.length hna a (u ++ c) rfl ha' huc heuc
          have hvval := ih b.length hnb b (v ++ c) rfl hb' hvc hevc
          calc
            eval t (i :: a) = eval t ((i :: u) ++ c) := by
              simp only [List.cons_append, eval_cons, huval]
            _ = eval t (i :: u) * eval t c := eval_append t _ _
            _ = eval t (j :: v) * eval t c := congrArg (fun z => z * eval t c) hbraid
            _ = eval t ((j :: v) ++ c) := (eval_append t _ _).symm
            _ = eval t (j :: b) := by
              simp only [List.cons_append, eval_cons, hvval]

end Feit.ReducedWordEvaluationR17
