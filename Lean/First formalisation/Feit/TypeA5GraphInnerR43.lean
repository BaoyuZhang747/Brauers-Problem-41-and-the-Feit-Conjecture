import Feit.TypeA5FullTwistProductR43
import Mathlib.Tactic.FinCases

/-! Original E6 graph correction: the SAME concrete A5 longest word
reverses all five generators, and its reversal is itself. Every word
equality below is an explicit quotient braid calculation. The final
algebra statements use actual generator images, not an inner-action input.
No whole-algebra scalar-square hypothesis is introduced. -/
noncomputable section
namespace Feit.TypeA5GraphInnerR43
open CoxeterHeckePresentationR2 TypeA5FullTwistProductR43
variable {R : Type*} [CommRing R]

private theorem word_append (q : R) (a b : List (Fin 5)) :
    word (simple q) (a ++ b) = word (simple q) a * word (simple q) b := by
  simp only [word, List.map_append, List.prod_append]

private theorem in_context (q : R) (pre post : List (Fin 5))
    {u v : List (Fin 5)} (h : word (simple q) u = word (simple q) v) :
    word (simple q) (pre ++ u ++ post) = word (simple q) (pre ++ v ++ post) := by
  simp only [word_append, h]

private theorem swap_step (q : R) (i j : Fin 5)
    (h : CoxeterMatrix.A 5 i j = 2) (pre post : List (Fin 5)) :
    word (simple q) (pre ++ [i,j] ++ post) =
      word (simple q) (pre ++ [j,i] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple] using
    braid_two R (CoxeterMatrix.A 5) (fun _ => q) i j h

private theorem braid_step (q : R) (i j : Fin 5)
    (h : CoxeterMatrix.A 5 i j = 3) (pre post : List (Fin 5)) :
    word (simple q) (pre ++ [i,j,i] ++ post) =
      word (simple q) (pre ++ [j,i,j] ++ post) := by
  apply in_context q pre post
  simpa only [word_cons, word_nil, mul_one, simple, mul_assoc] using
    braid_three R (CoxeterMatrix.A 5) (fun _ => q) i j h

private theorem opposition_0 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 0] = word (simple q) [4, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 0] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 0, 3, 2, 1, 0, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] [3, 2, 1, 0, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 3, 0, 2, 1, 0, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4] [2, 1, 0, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 3, 2, 0, 1, 0, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 3] [1, 0, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 3, 2, 1, 0, 1, 0] :=
      braid_step q 0 1 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 3, 2] [0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 4, 1, 3, 2, 1, 0, 1, 0] :=
      swap_step q 1 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2] [3, 2, 1, 0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 4, 3, 1, 2, 1, 0, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 4] [2, 1, 0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 4, 3, 2, 1, 2, 0, 1, 0] :=
      braid_step q 1 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 4, 3] [0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 2, 3, 2, 1, 2, 0, 1, 0] :=
      swap_step q 2 4 (by decide) [0, 1, 0, 2, 1, 0, 3] [3, 2, 1, 2, 0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 3, 1, 2, 0, 1, 0] :=
      braid_step q 2 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 4] [1, 2, 0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 1, 3, 2, 0, 1, 0] :=
      swap_step q 3 1 (by decide) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2] [2, 0, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 1, 3, 0, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 1, 3] [1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 3 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 4, 3, 2, 1] [2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 4, 3, 4, 2, 1, 0, 3, 2, 1, 0] :=
      braid_step q 3 4 (by decide) [0, 1, 0, 2, 1, 0] [2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 4, 3, 2, 4, 1, 0, 3, 2, 1, 0] :=
      swap_step q 4 2 (by decide) [0, 1, 0, 2, 1, 0, 4, 3] [1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 4, 3, 2, 1, 4, 0, 3, 2, 1, 0] :=
      swap_step q 4 1 (by decide) [0, 1, 0, 2, 1, 0, 4, 3, 2] [0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 4, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 4 0 (by decide) [0, 1, 0, 2, 1, 0, 4, 3, 2, 1] [3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 4, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 0, 2, 1] [3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 4, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 4 (by decide) [0, 1, 0, 2] [0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 4, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 2 4 (by decide) [0, 1, 0] [1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 4, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [0, 1] [2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 4, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 4 (by decide) [0] [0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [4, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [] [1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

private theorem opposition_1 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 1] = word (simple q) [3, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 1] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 0, 1, 0] :=
      braid_step q 1 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2] []
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 0, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3] [1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 0, 3, 2, 1, 0] :=
      swap_step q 3 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4] [2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 0, 4, 3, 2, 1, 0] :=
      swap_step q 4 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] [3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 3, 0, 2, 1, 0, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1] [2, 1, 0, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 3, 2, 0, 1, 0, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1, 3] [1, 0, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 3, 2, 1, 0, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 0 1 (by decide) [0, 1, 0, 2, 1, 3, 2] [0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 1, 2, 1, 0, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2] [2, 1, 0, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 2, 1, 2, 0, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 2 (by decide) [0, 1, 0, 2, 3] [0, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 2, 1, 0, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 1, 0, 2, 3, 2, 1] [1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 3, 2, 3, 1, 0, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 2 3 (by decide) [0, 1, 0] [1, 0, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 3, 2, 1, 3, 0, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 3 1 (by decide) [0, 1, 0, 3, 2] [0, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 3 0 (by decide) [0, 1, 0, 3, 2, 1] [2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 3, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1] [2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 3, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [0] [0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [3, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [] [1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

private theorem opposition_2 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 2] = word (simple q) [2, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 2] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 2, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1] []
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 1, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3] [0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 1, 3, 2, 1, 0] :=
      swap_step q 3 1 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4] [2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 1, 4, 3, 2, 1, 0] :=
      swap_step q 4 1 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] [3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 0, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [0, 1, 0, 2, 1, 0, 3, 2] [4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 0, 1, 0, 3, 2, 0, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1] [1, 0, 3, 2, 0, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 0, 1, 0, 3, 0, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 1, 2, 0, 1, 0, 3] [1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 0, 1, 0, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 3 0 (by decide) [0, 1, 2, 0, 1, 0] [2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 1, 0, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 0 1 (by decide) [0, 1, 2] [0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 2, 1, 2, 0, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 2 (by decide) [0] [0, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 2, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 2, 1] [1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [2, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [] [1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

private theorem opposition_3 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 3] = word (simple q) [1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 3] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 3, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1] []
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 3, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2] [0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 2, 3, 2, 1, 0] :=
      braid_step q 3 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4] [1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3, 2, 1, 0] :=
      swap_step q 4 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] [3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 2, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] [4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 1, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [0, 1, 0, 2, 1, 0, 3] [0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 1, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 3 1 (by decide) [0, 1, 0, 2, 1, 0] [2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 0, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [0, 1, 0, 2] [3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [0, 1, 0] [1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 0 1 (by decide) [] [0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

private theorem opposition_4 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] = word (simple q) [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 4] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 4, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1] []
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 4, 1, 0] :=
      swap_step q 1 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2] [0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 4, 2, 1, 0] :=
      swap_step q 2 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3] [1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 3, 4, 3, 2, 1, 0] :=
      braid_step q 4 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] [2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] [4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 3, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2, 1, 0, 3, 2] [0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 3 2 (by decide) [0, 1, 0, 2, 1, 0] [1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 2, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1, 0, 2, 1] [3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [0, 1, 0] [0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [0] [2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

private theorem reversal_fixed (q : R) :
    word (simple q) [4, 3, 4, 2, 3, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] := by
  calc
    word (simple q) [4, 3, 4, 2, 3, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] = word (simple q) [3, 4, 3, 2, 3, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      braid_step q 4 3 (by decide) [] [2, 3, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [3, 4, 2, 3, 2, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      braid_step q 3 2 (by decide) [3, 4] [4, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [3, 2, 4, 3, 2, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      swap_step q 4 2 (by decide) [3] [3, 2, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [3, 2, 4, 3, 4, 2, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      swap_step q 2 4 (by decide) [3, 2, 4, 3] [1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [3, 2, 3, 4, 3, 2, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      braid_step q 4 3 (by decide) [3, 2] [2, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 4, 3, 2, 1, 2, 3, 4, 0, 1, 2, 3, 4] :=
      braid_step q 3 2 (by decide) [] [4, 3, 2, 1, 2, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 4, 3, 1, 2, 1, 3, 4, 0, 1, 2, 3, 4] :=
      braid_step q 2 1 (by decide) [2, 3, 2, 4, 3] [3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 4, 1, 3, 2, 1, 3, 4, 0, 1, 2, 3, 4] :=
      swap_step q 3 1 (by decide) [2, 3, 2, 4] [2, 1, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 1, 4, 3, 2, 1, 3, 4, 0, 1, 2, 3, 4] :=
      swap_step q 4 1 (by decide) [2, 3, 2] [3, 2, 1, 3, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 1, 4, 3, 2, 3, 1, 4, 0, 1, 2, 3, 4] :=
      swap_step q 1 3 (by decide) [2, 3, 2, 1, 4, 3, 2] [4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 1, 4, 2, 3, 2, 1, 4, 0, 1, 2, 3, 4] :=
      braid_step q 3 2 (by decide) [2, 3, 2, 1, 4] [1, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 2, 1, 2, 4, 3, 2, 1, 4, 0, 1, 2, 3, 4] :=
      swap_step q 4 2 (by decide) [2, 3, 2, 1] [3, 2, 1, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 3, 1, 2, 1, 4, 3, 2, 1, 4, 0, 1, 2, 3, 4] :=
      braid_step q 2 1 (by decide) [2, 3] [4, 3, 2, 1, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 3, 2, 1, 4, 3, 2, 1, 4, 0, 1, 2, 3, 4] :=
      swap_step q 3 1 (by decide) [2] [2, 1, 4, 3, 2, 1, 4, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 3, 2, 1, 4, 3, 2, 4, 1, 0, 1, 2, 3, 4] :=
      swap_step q 1 4 (by decide) [2, 1, 3, 2, 1, 4, 3, 2] [0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 3, 2, 1, 4, 3, 4, 2, 1, 0, 1, 2, 3, 4] :=
      swap_step q 2 4 (by decide) [2, 1, 3, 2, 1, 4, 3] [1, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 3, 2, 1, 3, 4, 3, 2, 1, 0, 1, 2, 3, 4] :=
      braid_step q 4 3 (by decide) [2, 1, 3, 2, 1] [2, 1, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 3, 2, 3, 1, 4, 3, 2, 1, 0, 1, 2, 3, 4] :=
      swap_step q 1 3 (by decide) [2, 1, 3, 2] [4, 3, 2, 1, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 1, 2, 3, 2, 1, 4, 3, 2, 1, 0, 1, 2, 3, 4] :=
      braid_step q 3 2 (by decide) [2, 1] [1, 4, 3, 2, 1, 0, 1, 2, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 3, 2, 1, 0, 1, 2, 3, 4] :=
      braid_step q 2 1 (by decide) [] [3, 2, 1, 4, 3, 2, 1, 0, 1, 2, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 3, 2, 0, 1, 0, 2, 3, 4] :=
      braid_step q 1 0 (by decide) [1, 2, 1, 3, 2, 1, 4, 3, 2] [2, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 3, 0, 2, 1, 0, 2, 3, 4] :=
      swap_step q 2 0 (by decide) [1, 2, 1, 3, 2, 1, 4, 3] [1, 0, 2, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 0, 3, 2, 1, 0, 2, 3, 4] :=
      swap_step q 3 0 (by decide) [1, 2, 1, 3, 2, 1, 4] [2, 1, 0, 2, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 0, 3, 2, 1, 2, 0, 3, 4] :=
      swap_step q 0 2 (by decide) [1, 2, 1, 3, 2, 1, 4, 0, 3, 2, 1] [3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 4, 0, 3, 1, 2, 1, 0, 3, 4] :=
      braid_step q 2 1 (by decide) [1, 2, 1, 3, 2, 1, 4, 0, 3] [0, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 0, 4, 3, 1, 2, 1, 0, 3, 4] :=
      swap_step q 4 0 (by decide) [1, 2, 1, 3, 2, 1] [3, 1, 2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 0, 4, 1, 3, 2, 1, 0, 3, 4] :=
      swap_step q 3 1 (by decide) [1, 2, 1, 3, 2, 1, 0, 4] [2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 1, 0, 1, 4, 3, 2, 1, 0, 3, 4] :=
      swap_step q 4 1 (by decide) [1, 2, 1, 3, 2, 1, 0] [3, 2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 2, 0, 1, 0, 4, 3, 2, 1, 0, 3, 4] :=
      braid_step q 1 0 (by decide) [1, 2, 1, 3, 2] [4, 3, 2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 3, 0, 2, 1, 0, 4, 3, 2, 1, 0, 3, 4] :=
      swap_step q 2 0 (by decide) [1, 2, 1, 3] [1, 0, 4, 3, 2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0, 3, 4] :=
      swap_step q 3 0 (by decide) [1, 2, 1] [2, 1, 0, 4, 3, 2, 1, 0, 3, 4]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 3, 0, 4] :=
      swap_step q 0 3 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1] [4]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 3, 4, 0] :=
      swap_step q 0 4 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 3] []
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 3, 1, 4, 0] :=
      swap_step q 1 3 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2] [4, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 4, 2, 3, 2, 1, 4, 0] :=
      braid_step q 3 2 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 4] [1, 4, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3, 2, 1, 4, 0] :=
      swap_step q 4 2 (by decide) [1, 2, 1, 0, 3, 2, 1, 0] [3, 2, 1, 4, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3, 2, 4, 1, 0] :=
      swap_step q 1 4 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3, 2] [0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3, 4, 2, 1, 0] :=
      swap_step q 2 4 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 2, 4, 3] [1, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 0, 2, 3, 4, 3, 2, 1, 0] :=
      braid_step q 4 3 (by decide) [1, 2, 1, 0, 3, 2, 1, 0, 2] [2, 1, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 2, 1, 2, 0, 3, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [1, 2, 1, 0, 3, 2, 1] [3, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 2, 1, 0, 3, 1, 2, 1, 0, 3, 4, 3, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [1, 2, 1, 0, 3] [0, 3, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 2, 1, 0, 1, 3, 2, 1, 0, 3, 4, 3, 2, 1, 0] :=
      swap_step q 3 1 (by decide) [1, 2, 1, 0] [2, 1, 0, 3, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 2, 0, 1, 0, 3, 2, 1, 0, 3, 4, 3, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [1, 2] [3, 2, 1, 0, 3, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 2, 1, 0, 3, 2, 1, 0, 3, 4, 3, 2, 1, 0] :=
      swap_step q 2 0 (by decide) [1] [1, 0, 3, 2, 1, 0, 3, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 2, 1, 0, 3, 2, 1, 3, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [1, 0, 2, 1, 0, 3, 2, 1] [4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 2, 1, 0, 3, 2, 3, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [1, 0, 2, 1, 0, 3, 2] [0, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 2, 1, 0, 2, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 3 2 (by decide) [1, 0, 2, 1, 0] [1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 2, 1, 2, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [1, 0, 2, 1] [3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [1, 0, 1, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 2 1 (by decide) [1, 0] [0, 3, 2, 1, 0, 4, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] :=
      braid_step q 1 0 (by decide) [] [2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

theorem delta_mul_simple (q : R) (i : Fin 5) :
    delta q * simple q i = simple q i.rev * delta q := by
  fin_cases i
  · change delta q * simple q 0 = simple q 4 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_0 q
  · change delta q * simple q 1 = simple q 3 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_1 q
  · change delta q * simple q 2 = simple q 2 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_2 q
  · change delta q * simple q 3 = simple q 1 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_3 q
  · change delta q * simple q 4 = simple q 0 * delta q
    simpa only [delta, longestWord, word_cons, word_nil, mul_one, mul_assoc] using opposition_4 q

theorem delta_mul_graph (q : R) (f : TypeA R 6 q →ₐ[R] TypeA R 6 q)
    (hsimple : ∀ i, f (simple q i) = simple q i.rev) (x : TypeA R 6 q) :
    delta q * x = f x * delta q := by
  refine generator_induction R (CoxeterMatrix.A 5) (fun _ => q)
    (P := fun y => delta q * y = f y * delta q) ?_ ?_ ?_ ?_ x
  · intro r
    rw [f.commutes]
    exact (_root_.Algebra.commutes r (delta q)).symm
  · intro i
    change delta q * simple q i = f (simple q i) * delta q
    rw [hsimple]
    exact delta_mul_simple q i
  · intro a b ha hb
    rw [map_add, mul_add, add_mul, ha, hb]
  · intro a b ha hb
    rw [map_mul]
    calc
      delta q * (a * b) = (delta q * a) * b := (mul_assoc _ _ _).symm
      _ = (f a * delta q) * b := by rw [ha]
      _ = f a * (delta q * b) := mul_assoc _ _ _
      _ = f a * (f b * delta q) := by rw [hb]
      _ = (f a * f b) * delta q := (mul_assoc _ _ _).symm

theorem graph_delta (q : R) (f : TypeA R 6 q →ₐ[R] TypeA R 6 q)
    (hsimple : ∀ i, f (simple q i) = simple q i.rev) :
    f (delta q) = delta q := by
  have hf : f (delta q) = word (simple q) [4, 3, 4, 2, 3, 4, 1, 2, 3, 4, 0, 1, 2, 3, 4] := by
    change f (word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]) = _
    simp only [word_cons, word_nil, map_mul, map_one, hsimple]
    rfl
  exact hf.trans (reversal_fixed q)

end Feit.TypeA5GraphInnerR43
