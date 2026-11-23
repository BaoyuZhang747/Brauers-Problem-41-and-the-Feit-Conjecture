import Feit.CoxeterHeckePresentationR2

/-! Concrete A5 full twist, following the original six-letter argument.
Every finite word step uses a braid relation in the actual presented Hecke
algebra; no word equality or full-twist scalar is an input. The certificate
generator is not trusted: the displayed Lean proof checks every move.
The scalar formula from seminormal eigenvalues is a separate deduction. -/

noncomputable section
namespace Feit.TypeA5FullTwistProductR43
open CoxeterHeckePresentationR2
variable {R : Type*} [CommRing R]

def simple (q : R) (i : Fin 5) : TypeA R 6 q :=
  generator R (CoxeterMatrix.A 5) (fun _ => q) i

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

private theorem factor_1 (q : R) :
    word (simple q) [0] = word (simple q) [0] := by
  rfl

private theorem factor_2 (q : R) :
    word (simple q) [0, 1, 0] = word (simple q) [0, 1, 0] := by
  rfl

private theorem jucys_commute_2_0 (q : R) :
    word (simple q) [1, 0, 0, 1, 0] = word (simple q) [0, 1, 0, 0, 1] := by
  calc
    word (simple q) [1, 0, 0, 1, 0] = word (simple q) [1, 0, 1, 0, 1] :=
      braid_step q 0 1 (by decide) [1, 0] []
    _ = word (simple q) [0, 1, 0, 0, 1] :=
      braid_step q 1 0 (by decide) [] [0, 1]

private theorem factor_3 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0] = word (simple q) [0, 1, 2, 0, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0] = word (simple q) [0, 1, 2, 0, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1] [1, 0]

private theorem jucys_commute_3_0 (q : R) :
    word (simple q) [2, 1, 0, 0, 1, 2, 0] = word (simple q) [0, 2, 1, 0, 0, 1, 2] := by
  calc
    word (simple q) [2, 1, 0, 0, 1, 2, 0] = word (simple q) [2, 1, 0, 0, 1, 0, 2] :=
      swap_step q 2 0 (by decide) [2, 1, 0, 0, 1] []
    _ = word (simple q) [2, 1, 0, 1, 0, 1, 2] :=
      braid_step q 0 1 (by decide) [2, 1, 0] [2]
    _ = word (simple q) [2, 0, 1, 0, 0, 1, 2] :=
      braid_step q 1 0 (by decide) [2] [0, 1, 2]
    _ = word (simple q) [0, 2, 1, 0, 0, 1, 2] :=
      swap_step q 2 0 (by decide) [] [1, 0, 0, 1, 2]

private theorem jucys_commute_3_1 (q : R) :
    word (simple q) [2, 1, 0, 0, 1, 2, 1] = word (simple q) [1, 2, 1, 0, 0, 1, 2] := by
  calc
    word (simple q) [2, 1, 0, 0, 1, 2, 1] = word (simple q) [2, 1, 0, 0, 2, 1, 2] :=
      braid_step q 1 2 (by decide) [2, 1, 0, 0] []
    _ = word (simple q) [2, 1, 0, 2, 0, 1, 2] :=
      swap_step q 0 2 (by decide) [2, 1, 0] [1, 2]
    _ = word (simple q) [2, 1, 2, 0, 0, 1, 2] :=
      swap_step q 0 2 (by decide) [2, 1] [0, 1, 2]
    _ = word (simple q) [1, 2, 1, 0, 0, 1, 2] :=
      braid_step q 2 1 (by decide) [] [0, 0, 1, 2]

private theorem factor_4 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] = word (simple q) [0, 1, 2, 3, 0, 1, 0, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] = word (simple q) [0, 1, 0, 2, 1, 3, 0, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1] [2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 1, 0, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2] [0, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 0, 3, 1, 0, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1] [3, 1, 0, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 3, 0, 1, 0, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 2] [1, 0, 2, 1, 0]

private theorem jucys_commute_4_0 (q : R) :
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 0] = word (simple q) [0, 3, 2, 1, 0, 0, 1, 2, 3] := by
  calc
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 0] = word (simple q) [3, 2, 1, 0, 0, 1, 2, 0, 3] :=
      swap_step q 3 0 (by decide) [3, 2, 1, 0, 0, 1, 2] []
    _ = word (simple q) [3, 2, 1, 0, 0, 1, 0, 2, 3] :=
      swap_step q 2 0 (by decide) [3, 2, 1, 0, 0, 1] [3]
    _ = word (simple q) [3, 2, 1, 0, 1, 0, 1, 2, 3] :=
      braid_step q 0 1 (by decide) [3, 2, 1, 0] [2, 3]
    _ = word (simple q) [3, 2, 0, 1, 0, 0, 1, 2, 3] :=
      braid_step q 1 0 (by decide) [3, 2] [0, 1, 2, 3]
    _ = word (simple q) [3, 0, 2, 1, 0, 0, 1, 2, 3] :=
      swap_step q 2 0 (by decide) [3] [1, 0, 0, 1, 2, 3]
    _ = word (simple q) [0, 3, 2, 1, 0, 0, 1, 2, 3] :=
      swap_step q 3 0 (by decide) [] [2, 1, 0, 0, 1, 2, 3]

private theorem jucys_commute_4_1 (q : R) :
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 1] = word (simple q) [1, 3, 2, 1, 0, 0, 1, 2, 3] := by
  calc
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 1] = word (simple q) [3, 2, 1, 0, 0, 1, 2, 1, 3] :=
      swap_step q 3 1 (by decide) [3, 2, 1, 0, 0, 1, 2] []
    _ = word (simple q) [3, 2, 1, 0, 0, 2, 1, 2, 3] :=
      braid_step q 1 2 (by decide) [3, 2, 1, 0, 0] [3]
    _ = word (simple q) [3, 2, 1, 0, 2, 0, 1, 2, 3] :=
      swap_step q 0 2 (by decide) [3, 2, 1, 0] [1, 2, 3]
    _ = word (simple q) [3, 2, 1, 2, 0, 0, 1, 2, 3] :=
      swap_step q 0 2 (by decide) [3, 2, 1] [0, 1, 2, 3]
    _ = word (simple q) [3, 1, 2, 1, 0, 0, 1, 2, 3] :=
      braid_step q 2 1 (by decide) [3] [0, 0, 1, 2, 3]
    _ = word (simple q) [1, 3, 2, 1, 0, 0, 1, 2, 3] :=
      swap_step q 3 1 (by decide) [] [2, 1, 0, 0, 1, 2, 3]

private theorem jucys_commute_4_2 (q : R) :
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 2] = word (simple q) [2, 3, 2, 1, 0, 0, 1, 2, 3] := by
  calc
    word (simple q) [3, 2, 1, 0, 0, 1, 2, 3, 2] = word (simple q) [3, 2, 1, 0, 0, 1, 3, 2, 3] :=
      braid_step q 2 3 (by decide) [3, 2, 1, 0, 0, 1] []
    _ = word (simple q) [3, 2, 1, 0, 0, 3, 1, 2, 3] :=
      swap_step q 1 3 (by decide) [3, 2, 1, 0, 0] [2, 3]
    _ = word (simple q) [3, 2, 1, 0, 3, 0, 1, 2, 3] :=
      swap_step q 0 3 (by decide) [3, 2, 1, 0] [1, 2, 3]
    _ = word (simple q) [3, 2, 1, 3, 0, 0, 1, 2, 3] :=
      swap_step q 0 3 (by decide) [3, 2, 1] [0, 1, 2, 3]
    _ = word (simple q) [3, 2, 3, 1, 0, 0, 1, 2, 3] :=
      swap_step q 1 3 (by decide) [3, 2] [0, 0, 1, 2, 3]
    _ = word (simple q) [2, 3, 2, 1, 0, 0, 1, 2, 3] :=
      braid_step q 3 2 (by decide) [] [1, 0, 0, 1, 2, 3]

private theorem factor_5 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] = word (simple q) [0, 1, 2, 3, 4, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] := by
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 4, 0, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2, 1] [3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 4, 1, 0, 3, 2, 1, 0] :=
      swap_step q 1 4 (by decide) [0, 1, 0, 2, 1, 0, 3, 2] [0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 0, 3, 4, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 2 4 (by decide) [0, 1, 0, 2, 1, 0, 3] [1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 3, 0, 4, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 0, 2, 1] [4, 2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 1, 3, 4, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 0, 2, 1, 3] [2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 1, 4, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 1 3 (by decide) [0, 1, 0, 2] [4, 0, 2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 0, 2, 3, 4, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 1 4 (by decide) [0, 1, 0, 2, 3] [0, 2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 0, 3, 4, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 0 2 (by decide) [0, 1] [3, 4, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 3, 0, 4, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 0 3 (by decide) [0, 1, 2] [4, 1, 0, 2, 1, 0, 3, 2, 1, 0]
    _ = word (simple q) [0, 1, 2, 3, 4, 0, 1, 0, 2, 1, 0, 3, 2, 1, 0] :=
      swap_step q 0 4 (by decide) [0, 1, 2, 3] [1, 0, 2, 1, 0, 3, 2, 1, 0]

private theorem jucys_commute_5_0 (q : R) :
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 0] = word (simple q) [0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] := by
  calc
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 0] = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 0, 4] :=
      swap_step q 4 0 (by decide) [4, 3, 2, 1, 0, 0, 1, 2, 3] []
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 0, 3, 4] :=
      swap_step q 3 0 (by decide) [4, 3, 2, 1, 0, 0, 1, 2] [4]
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 1, 0, 2, 3, 4] :=
      swap_step q 2 0 (by decide) [4, 3, 2, 1, 0, 0, 1] [3, 4]
    _ = word (simple q) [4, 3, 2, 1, 0, 1, 0, 1, 2, 3, 4] :=
      braid_step q 0 1 (by decide) [4, 3, 2, 1, 0] [2, 3, 4]
    _ = word (simple q) [4, 3, 2, 0, 1, 0, 0, 1, 2, 3, 4] :=
      braid_step q 1 0 (by decide) [4, 3, 2] [0, 1, 2, 3, 4]
    _ = word (simple q) [4, 3, 0, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 2 0 (by decide) [4, 3] [1, 0, 0, 1, 2, 3, 4]
    _ = word (simple q) [4, 0, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 3 0 (by decide) [4] [2, 1, 0, 0, 1, 2, 3, 4]
    _ = word (simple q) [0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 4 0 (by decide) [] [3, 2, 1, 0, 0, 1, 2, 3, 4]

private theorem jucys_commute_5_1 (q : R) :
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 1] = word (simple q) [1, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] := by
  calc
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 1] = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 1, 4] :=
      swap_step q 4 1 (by decide) [4, 3, 2, 1, 0, 0, 1, 2, 3] []
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 1, 3, 4] :=
      swap_step q 3 1 (by decide) [4, 3, 2, 1, 0, 0, 1, 2] [4]
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 2, 1, 2, 3, 4] :=
      braid_step q 1 2 (by decide) [4, 3, 2, 1, 0, 0] [3, 4]
    _ = word (simple q) [4, 3, 2, 1, 0, 2, 0, 1, 2, 3, 4] :=
      swap_step q 0 2 (by decide) [4, 3, 2, 1, 0] [1, 2, 3, 4]
    _ = word (simple q) [4, 3, 2, 1, 2, 0, 0, 1, 2, 3, 4] :=
      swap_step q 0 2 (by decide) [4, 3, 2, 1] [0, 1, 2, 3, 4]
    _ = word (simple q) [4, 3, 1, 2, 1, 0, 0, 1, 2, 3, 4] :=
      braid_step q 2 1 (by decide) [4, 3] [0, 0, 1, 2, 3, 4]
    _ = word (simple q) [4, 1, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 3 1 (by decide) [4] [2, 1, 0, 0, 1, 2, 3, 4]
    _ = word (simple q) [1, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 4 1 (by decide) [] [3, 2, 1, 0, 0, 1, 2, 3, 4]

private theorem jucys_commute_5_2 (q : R) :
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 2] = word (simple q) [2, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] := by
  calc
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 2] = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 2, 4] :=
      swap_step q 4 2 (by decide) [4, 3, 2, 1, 0, 0, 1, 2, 3] []
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 1, 3, 2, 3, 4] :=
      braid_step q 2 3 (by decide) [4, 3, 2, 1, 0, 0, 1] [4]
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 3, 1, 2, 3, 4] :=
      swap_step q 1 3 (by decide) [4, 3, 2, 1, 0, 0] [2, 3, 4]
    _ = word (simple q) [4, 3, 2, 1, 0, 3, 0, 1, 2, 3, 4] :=
      swap_step q 0 3 (by decide) [4, 3, 2, 1, 0] [1, 2, 3, 4]
    _ = word (simple q) [4, 3, 2, 1, 3, 0, 0, 1, 2, 3, 4] :=
      swap_step q 0 3 (by decide) [4, 3, 2, 1] [0, 1, 2, 3, 4]
    _ = word (simple q) [4, 3, 2, 3, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 1 3 (by decide) [4, 3, 2] [0, 0, 1, 2, 3, 4]
    _ = word (simple q) [4, 2, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      braid_step q 3 2 (by decide) [4] [1, 0, 0, 1, 2, 3, 4]
    _ = word (simple q) [2, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 4 2 (by decide) [] [3, 2, 1, 0, 0, 1, 2, 3, 4]

private theorem jucys_commute_5_3 (q : R) :
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 3] = word (simple q) [3, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] := by
  calc
    word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 3] = word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 4, 3, 4] :=
      braid_step q 3 4 (by decide) [4, 3, 2, 1, 0, 0, 1, 2] []
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 1, 4, 2, 3, 4] :=
      swap_step q 2 4 (by decide) [4, 3, 2, 1, 0, 0, 1] [3, 4]
    _ = word (simple q) [4, 3, 2, 1, 0, 0, 4, 1, 2, 3, 4] :=
      swap_step q 1 4 (by decide) [4, 3, 2, 1, 0, 0] [2, 3, 4]
    _ = word (simple q) [4, 3, 2, 1, 0, 4, 0, 1, 2, 3, 4] :=
      swap_step q 0 4 (by decide) [4, 3, 2, 1, 0] [1, 2, 3, 4]
    _ = word (simple q) [4, 3, 2, 1, 4, 0, 0, 1, 2, 3, 4] :=
      swap_step q 0 4 (by decide) [4, 3, 2, 1] [0, 1, 2, 3, 4]
    _ = word (simple q) [4, 3, 2, 4, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 1 4 (by decide) [4, 3, 2] [0, 0, 1, 2, 3, 4]
    _ = word (simple q) [4, 3, 4, 2, 1, 0, 0, 1, 2, 3, 4] :=
      swap_step q 2 4 (by decide) [4, 3] [1, 0, 0, 1, 2, 3, 4]
    _ = word (simple q) [3, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4] :=
      braid_step q 4 3 (by decide) [] [2, 1, 0, 0, 1, 2, 3, 4]

private theorem square_step {A : Type*} [Monoid A] (a u v : A)
    (h : a * v = u * a) (hc : Commute (v * u) a) :
    (a * v) ^ 2 = a ^ 2 * (v * u) := by
  calc
    (a * v) ^ 2 = (a * v) * (u * a) := by
      simpa only [pow_two] using congrArg (fun b => (a * v) * b) h
    _ = a * ((v * u) * a) := by simp only [mul_assoc]
    _ = a * (a * (v * u)) := congrArg (fun b => a * b) hc.eq
    _ = a ^ 2 * (v * u) := by simp only [pow_two, mul_assoc]

private theorem step_1 (q : R) :
    word (simple q) [0] ^ 2 =
      word (simple q) [] ^ 2 * word (simple q) [0, 0] := by
  have hf : word (simple q) [] * word (simple q) [0] =
      word (simple q) [0] * word (simple q) [] := by
    simpa only [word_cons, word_nil, mul_one, one_mul, mul_assoc] using factor_1 q
  have hc : Commute (word (simple q) [0, 0])
      (word (simple q) []) := Commute.one_right _
  have hs := square_step (word (simple q) [])
    (word (simple q) [0]) (word (simple q) [0]) hf
    (by simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc] using hc)
  simpa only [word_cons, word_nil, mul_one, one_mul, mul_assoc] using hs

private theorem yc_2_0 (q : R) :
    Commute (word (simple q) [1, 0, 0, 1]) (simple q 0) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_2_0 q

private theorem step_2 (q : R) :
    word (simple q) [0, 1, 0] ^ 2 =
      word (simple q) [0] ^ 2 * word (simple q) [1, 0, 0, 1] := by
  have hf : word (simple q) [0] * word (simple q) [1, 0] =
      word (simple q) [0, 1] * word (simple q) [0] := by
    simpa only [word_cons, word_nil, mul_one, mul_assoc] using factor_2 q
  have hc : Commute (word (simple q) [1, 0, 0, 1])
      (word (simple q) [0]) := (yc_2_0 q).mul_right (Commute.one_right _)
  have hs := square_step (word (simple q) [0])
    (word (simple q) [0, 1]) (word (simple q) [1, 0]) hf
    (by simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc] using hc)
  simpa only [word_cons, word_nil, mul_one, mul_assoc] using hs

private theorem yc_3_0 (q : R) :
    Commute (word (simple q) [2, 1, 0, 0, 1, 2]) (simple q 0) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_3_0 q

private theorem yc_3_1 (q : R) :
    Commute (word (simple q) [2, 1, 0, 0, 1, 2]) (simple q 1) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_3_1 q

private theorem step_3 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0] ^ 2 =
      word (simple q) [0, 1, 0] ^ 2 * word (simple q) [2, 1, 0, 0, 1, 2] := by
  have hf : word (simple q) [0, 1, 0] * word (simple q) [2, 1, 0] =
      word (simple q) [0, 1, 2] * word (simple q) [0, 1, 0] := by
    simpa only [word_cons, word_nil, mul_one, mul_assoc] using factor_3 q
  have hc : Commute (word (simple q) [2, 1, 0, 0, 1, 2])
      (word (simple q) [0, 1, 0]) := (yc_3_0 q).mul_right ((yc_3_1 q).mul_right ((yc_3_0 q).mul_right (Commute.one_right _)))
  have hs := square_step (word (simple q) [0, 1, 0])
    (word (simple q) [0, 1, 2]) (word (simple q) [2, 1, 0]) hf
    (by simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc] using hc)
  simpa only [word_cons, word_nil, mul_one, mul_assoc] using hs

private theorem yc_4_0 (q : R) :
    Commute (word (simple q) [3, 2, 1, 0, 0, 1, 2, 3]) (simple q 0) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_4_0 q

private theorem yc_4_1 (q : R) :
    Commute (word (simple q) [3, 2, 1, 0, 0, 1, 2, 3]) (simple q 1) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_4_1 q

private theorem yc_4_2 (q : R) :
    Commute (word (simple q) [3, 2, 1, 0, 0, 1, 2, 3]) (simple q 2) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_4_2 q

private theorem step_4 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] ^ 2 =
      word (simple q) [0, 1, 0, 2, 1, 0] ^ 2 * word (simple q) [3, 2, 1, 0, 0, 1, 2, 3] := by
  have hf : word (simple q) [0, 1, 0, 2, 1, 0] * word (simple q) [3, 2, 1, 0] =
      word (simple q) [0, 1, 2, 3] * word (simple q) [0, 1, 0, 2, 1, 0] := by
    simpa only [word_cons, word_nil, mul_one, mul_assoc] using factor_4 q
  have hc : Commute (word (simple q) [3, 2, 1, 0, 0, 1, 2, 3])
      (word (simple q) [0, 1, 0, 2, 1, 0]) := (yc_4_0 q).mul_right ((yc_4_1 q).mul_right ((yc_4_0 q).mul_right ((yc_4_2 q).mul_right ((yc_4_1 q).mul_right ((yc_4_0 q).mul_right (Commute.one_right _))))))
  have hs := square_step (word (simple q) [0, 1, 0, 2, 1, 0])
    (word (simple q) [0, 1, 2, 3]) (word (simple q) [3, 2, 1, 0]) hf
    (by simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc] using hc)
  simpa only [word_cons, word_nil, mul_one, mul_assoc] using hs

private theorem yc_5_0 (q : R) :
    Commute (word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4]) (simple q 0) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_5_0 q

private theorem yc_5_1 (q : R) :
    Commute (word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4]) (simple q 1) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_5_1 q

private theorem yc_5_2 (q : R) :
    Commute (word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4]) (simple q 2) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_5_2 q

private theorem yc_5_3 (q : R) :
    Commute (word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4]) (simple q 3) := by
  simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc]
    using jucys_commute_5_3 q

private theorem step_5 (q : R) :
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] ^ 2 =
      word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] ^ 2 * word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4] := by
  have hf : word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] * word (simple q) [4, 3, 2, 1, 0] =
      word (simple q) [0, 1, 2, 3, 4] * word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] := by
    simpa only [word_cons, word_nil, mul_one, mul_assoc] using factor_5 q
  have hc : Commute (word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4])
      (word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0]) := (yc_5_0 q).mul_right ((yc_5_1 q).mul_right ((yc_5_0 q).mul_right ((yc_5_2 q).mul_right ((yc_5_1 q).mul_right ((yc_5_0 q).mul_right ((yc_5_3 q).mul_right ((yc_5_2 q).mul_right ((yc_5_1 q).mul_right ((yc_5_0 q).mul_right (Commute.one_right _))))))))))
  have hs := square_step (word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0])
    (word (simple q) [0, 1, 2, 3, 4]) (word (simple q) [4, 3, 2, 1, 0]) hf
    (by simpa only [Commute, SemiconjBy, word_cons, word_nil, mul_one, mul_assoc] using hc)
  simpa only [word_cons, word_nil, mul_one, mul_assoc] using hs

def longestWord : List (Fin 5) := [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0]

def delta (q : R) : TypeA R 6 q := word (simple q) longestWord

/-- The six manuscript Y_k; the first is the identity. -/
def jucys (q : R) : Fin 6 → TypeA R 6 q :=
  ![1, word (simple q) [0, 0], word (simple q) [1, 0, 0, 1], word (simple q) [2, 1, 0, 0, 1, 2], word (simple q) [3, 2, 1, 0, 0, 1, 2, 3], word (simple q) [4, 3, 2, 1, 0, 0, 1, 2, 3, 4]]

theorem full_twist_product (q : R) :
    delta q ^ 2 = (List.ofFn (jucys q)).prod := by
  change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0, 4, 3, 2, 1, 0] ^ 2 = _
  rw [step_5, step_4, step_3, step_2, step_1]
  simp only [jucys, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, Matrix.cons_val_zero, Matrix.cons_val_succ,
    word_nil, one_pow, one_mul, mul_one, mul_assoc]

theorem full_twist_image {A : Type*} [Monoid A]
    (q : R) (f : TypeA R 6 q →* A) :
    f (delta q) ^ 2 = (List.ofFn (fun i => f (jucys q i))).prod := by
  simpa only [map_pow, map_list_prod, List.map_ofFn, Function.comp_def] using
    congrArg f (full_twist_product q)

end Feit.TypeA5FullTwistProductR43
