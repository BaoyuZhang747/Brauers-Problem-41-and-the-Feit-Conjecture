import Feit.CoxeterHeckePresentationR2
import Mathlib.Tactic.FinCases

/-! The concrete ten-letter type-A4 word reverses the four actual Hecke
generators, and its square is central. Every word equality below uses only
the quotient's two- or three-letter braid relation in an explicit context.
No Coxeter basis, simple component, or scalar-square formula is assumed. -/
noncomputable section
namespace Feit.TypeA4LongestWordR13
open CoxeterHeckePresentationR2

variable {R : Type*} [CommRing R]

def simple (q : R) (i : Fin 4) : TypeA R 5 q :=
  generator R (CoxeterMatrix.A 4) (fun _ => q) i

def longestWord : List (Fin 4) := [0, 1, 0, 2, 1, 0, 3, 2, 1, 0]

def delta (q : R) : TypeA R 5 q := word (simple q) longestWord

private theorem word_append (q : R) (a b : List (Fin 4)) :
    word (simple q) (a ++ b) = word (simple q) a * word (simple q) b := by
  simp only [word, List.map_append, List.prod_append]

private theorem in_context (q : R) (pre post : List (Fin 4))
    {u v : List (Fin 4)} (h : word (simple q) u = word (simple q) v) :
    word (simple q) (pre ++ u ++ post) = word (simple q) (pre ++ v ++ post) := by
  simp only [word_append, h]

private theorem swap_step (q : R) (i j : Fin 4)
    (h : CoxeterMatrix.A 4 i j = 2) (pre post : List (Fin 4)) :
    word (simple q) (pre ++ [i, j] ++ post) =
      word (simple q) (pre ++ [j, i] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple] using
    braid_two R (CoxeterMatrix.A 4) (fun _ => q) i j h

private theorem braid_step (q : R) (i j : Fin 4)
    (h : CoxeterMatrix.A 4 i j = 3) (pre post : List (Fin 4)) :
    word (simple q) (pre ++ [i, j, i] ++ post) =
      word (simple q) (pre ++ [j, i, j] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple, mul_assoc] using
    braid_three R (CoxeterMatrix.A 4) (fun _ => q) i j h

theorem opposition_word (q : R) (i : Fin 4) :
    word (simple q) (longestWord ++ [i]) =
      word (simple q) ([i.rev] ++ longestWord) := by
  fin_cases i
  · change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 0] =
      word (simple q) [3, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    calc
      word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 0] =
        word (simple q) [0, 1, 0, 2, 1, 3, 0, 2, 1, 0, 0] :=
          swap_step q 0 3 (by decide) [0, 1, 0, 2, 1] [2, 1, 0, 0]
      _ =
        word (simple q) [0, 1, 0, 2, 3, 1, 0, 2, 1, 0, 0] :=
          swap_step q 1 3 (by decide) [0, 1, 0, 2] [0, 2, 1, 0, 0]
      _ =
        word (simple q) [0, 1, 0, 2, 3, 1, 2, 0, 1, 0, 0] :=
          swap_step q 0 2 (by decide) [0, 1, 0, 2, 3, 1] [1, 0, 0]
      _ =
        word (simple q) [0, 1, 0, 2, 3, 1, 2, 1, 0, 1, 0] :=
          braid_step q 0 1 (by decide) [0, 1, 0, 2, 3, 1, 2] [0]
      _ =
        word (simple q) [0, 1, 0, 2, 3, 2, 1, 2, 0, 1, 0] :=
          braid_step q 1 2 (by decide) [0, 1, 0, 2, 3] [0, 1, 0]
      _ =
        word (simple q) [0, 1, 0, 2, 3, 2, 1, 0, 2, 1, 0] :=
          swap_step q 2 0 (by decide) [0, 1, 0, 2, 3, 2, 1] [1, 0]
      _ =
        word (simple q) [0, 1, 0, 3, 2, 3, 1, 0, 2, 1, 0] :=
          braid_step q 2 3 (by decide) [0, 1, 0] [1, 0, 2, 1, 0]
      _ =
        word (simple q) [0, 1, 3, 0, 2, 3, 1, 0, 2, 1, 0] :=
          swap_step q 0 3 (by decide) [0, 1] [2, 3, 1, 0, 2, 1, 0]
      _ =
        word (simple q) [0, 3, 1, 0, 2, 3, 1, 0, 2, 1, 0] :=
          swap_step q 1 3 (by decide) [0] [0, 2, 3, 1, 0, 2, 1, 0]
      _ =
        word (simple q) [3, 0, 1, 0, 2, 3, 1, 0, 2, 1, 0] :=
          swap_step q 0 3 (by decide) [] [1, 0, 2, 3, 1, 0, 2, 1, 0]
      _ =
        word (simple q) [3, 0, 1, 0, 2, 1, 3, 0, 2, 1, 0] :=
          swap_step q 3 1 (by decide) [3, 0, 1, 0, 2] [0, 2, 1, 0]
      _ =
        word (simple q) [3, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
          swap_step q 3 0 (by decide) [3, 0, 1, 0, 2, 1] [2, 1, 0]
  · change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 1] =
      word (simple q) [2, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    calc
      word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 1] =
        word (simple q) [0, 1, 2, 0, 1, 0, 3, 2, 1, 0, 1] :=
          swap_step q 0 2 (by decide) [0, 1] [1, 0, 3, 2, 1, 0, 1]
      _ =
        word (simple q) [0, 1, 2, 1, 0, 1, 3, 2, 1, 0, 1] :=
          braid_step q 0 1 (by decide) [0, 1, 2] [3, 2, 1, 0, 1]
      _ =
        word (simple q) [0, 2, 1, 2, 0, 1, 3, 2, 1, 0, 1] :=
          braid_step q 1 2 (by decide) [0] [0, 1, 3, 2, 1, 0, 1]
      _ =
        word (simple q) [2, 0, 1, 2, 0, 1, 3, 2, 1, 0, 1] :=
          swap_step q 0 2 (by decide) [] [1, 2, 0, 1, 3, 2, 1, 0, 1]
      _ =
        word (simple q) [2, 0, 1, 0, 2, 1, 3, 2, 1, 0, 1] :=
          swap_step q 2 0 (by decide) [2, 0, 1] [1, 3, 2, 1, 0, 1]
      _ =
        word (simple q) [2, 0, 1, 0, 2, 1, 3, 2, 0, 1, 0] :=
          braid_step q 1 0 (by decide) [2, 0, 1, 0, 2, 1, 3, 2] []
      _ =
        word (simple q) [2, 0, 1, 0, 2, 1, 3, 0, 2, 1, 0] :=
          swap_step q 2 0 (by decide) [2, 0, 1, 0, 2, 1, 3] [1, 0]
      _ =
        word (simple q) [2, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
          swap_step q 3 0 (by decide) [2, 0, 1, 0, 2, 1] [2, 1, 0]
  · change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 2] =
      word (simple q) [1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    calc
      word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 2] =
        word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 2, 0] :=
          swap_step q 0 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] []
      _ =
        word (simple q) [1, 0, 1, 2, 1, 0, 3, 2, 1, 2, 0] :=
          braid_step q 0 1 (by decide) [] [2, 1, 0, 3, 2, 1, 2, 0]
      _ =
        word (simple q) [1, 0, 1, 2, 1, 0, 3, 1, 2, 1, 0] :=
          braid_step q 2 1 (by decide) [1, 0, 1, 2, 1, 0, 3] [0]
      _ =
        word (simple q) [1, 0, 1, 2, 1, 0, 1, 3, 2, 1, 0] :=
          swap_step q 3 1 (by decide) [1, 0, 1, 2, 1, 0] [2, 1, 0]
      _ =
        word (simple q) [1, 0, 1, 2, 0, 1, 0, 3, 2, 1, 0] :=
          braid_step q 1 0 (by decide) [1, 0, 1, 2] [3, 2, 1, 0]
      _ =
        word (simple q) [1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
          swap_step q 2 0 (by decide) [1, 0, 1] [1, 0, 3, 2, 1, 0]
  · change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 3] =
      word (simple q) [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    calc
      word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 3] =
        word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 0] :=
          swap_step q 0 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] []
      _ =
        word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 3, 1, 0] :=
          swap_step q 1 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2] [0]
      _ =
        word (simple q) [0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 0] :=
          braid_step q 3 2 (by decide) [0, 1, 0, 2, 1, 0] [1, 0]
      _ =
        word (simple q) [0, 1, 0, 2, 1, 2, 0, 3, 2, 1, 0] :=
          swap_step q 0 2 (by decide) [0, 1, 0, 2, 1] [3, 2, 1, 0]
      _ =
        word (simple q) [0, 1, 0, 1, 2, 1, 0, 3, 2, 1, 0] :=
          braid_step q 2 1 (by decide) [0, 1, 0] [0, 3, 2, 1, 0]
      _ =
        word (simple q) [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
          braid_step q 1 0 (by decide) [0] [2, 1, 0, 3, 2, 1, 0]

theorem delta_mul_simple (q : R) (i : Fin 4) :
    delta q * simple q i = simple q i.rev * delta q := by
  simpa only [word_append, word_cons, word_nil, mul_one, delta] using opposition_word q i

theorem delta_sq_mul_simple (q : R) (i : Fin 4) :
    delta q ^ 2 * simple q i = simple q i * delta q ^ 2 := by
  calc
    delta q ^ 2 * simple q i = delta q * (delta q * simple q i) := by
      rw [pow_two, mul_assoc]
    _ = delta q * (simple q i.rev * delta q) := by rw [delta_mul_simple]
    _ = (delta q * simple q i.rev) * delta q := by rw [mul_assoc]
    _ = (simple q i * delta q) * delta q := by rw [delta_mul_simple, Fin.rev_rev]
    _ = simple q i * delta q ^ 2 := by rw [pow_two, mul_assoc]

theorem delta_sq_central (q : R) (x : TypeA R 5 q) :
    delta q ^ 2 * x = x * delta q ^ 2 := by
  refine generator_induction R (CoxeterMatrix.A 4) (fun _ => q)
    (P := fun y => delta q ^ 2 * y = y * delta q ^ 2) ?_ ?_ ?_ ?_ x
  · intro r
    exact (_root_.Algebra.commutes r (delta q ^ 2)).symm
  · intro i
    exact delta_sq_mul_simple q i
  · intro x y hx hy
    rw [mul_add, add_mul, hx, hy]
  · intro x y hx hy
    calc
      delta q ^ 2 * (x * y) = (delta q ^ 2 * x) * y := by rw [mul_assoc]
      _ = (x * delta q ^ 2) * y := by rw [hx]
      _ = x * (delta q ^ 2 * y) := by rw [mul_assoc]
      _ = x * (y * delta q ^ 2) := by rw [hy]
      _ = (x * y) * delta q ^ 2 := by rw [mul_assoc]

end Feit.TypeA4LongestWordR13
