import Feit.TypeA4LongestWordR13

/-! Reversal of the actual type-A4 longest word, proved by an explicit
sequence of braid relations. Consequently any representation with
self-adjoint generator images has self-adjoint longest-word image. -/
noncomputable section
namespace Feit.TypeA4LongestWordAdjointR13
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {R : Type*} [CommRing R]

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

theorem word_reverse (q : R) :
    word (simple q) longestWord = word (simple q) longestWord.reverse := by
  change word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] = word (simple q) [0, 1, 2, 3, 0, 1, 2, 0, 1, 0]
  calc
    word (simple q) [0, 1, 0, 2, 1, 0, 3, 2, 1, 0] =
      word (simple q) [0, 1, 2, 0, 1, 0, 3, 2, 1, 0] :=
        swap_step q 0 2 (by decide) [0, 1] [1, 0, 3, 2, 1, 0]
    _ =
      word (simple q) [0, 1, 2, 0, 1, 3, 0, 2, 1, 0] :=
        swap_step q 0 3 (by decide) [0, 1, 2, 0, 1] [2, 1, 0]
    _ =
      word (simple q) [0, 1, 2, 0, 3, 1, 0, 2, 1, 0] :=
        swap_step q 1 3 (by decide) [0, 1, 2, 0] [0, 2, 1, 0]
    _ =
      word (simple q) [0, 1, 2, 3, 0, 1, 0, 2, 1, 0] :=
        swap_step q 0 3 (by decide) [0, 1, 2] [1, 0, 2, 1, 0]
    _ =
      word (simple q) [0, 1, 2, 3, 0, 1, 2, 0, 1, 0] :=
        swap_step q 0 2 (by decide) [0, 1, 2, 3, 0, 1] [1, 0]

theorem star_word {q : R} {S : Type*} [Semiring S] [StarRing S]
    (f : TypeA R 5 q →+* S)
    (hself : ∀ i, star (f (simple q i)) = f (simple q i)) (w : List (Fin 4)) :
    star (f (word (simple q) w)) = f (word (simple q) w.reverse) := by
  induction w with
  | nil => simp only [word_nil, map_one, star_one, List.reverse_nil]
  | cons i w ih =>
    rw [word_cons, map_mul, star_mul, hself, ih, List.reverse_cons, word_append]
    simp only [map_mul, word_cons, word_nil, mul_one]

theorem delta_selfAdjoint {S : Type*} [Semiring S] [StarRing S]
    (q : R) (f : TypeA R 5 q →+* S)
    (hself : ∀ i, star (f (simple q i)) = f (simple q i)) :
    star (f (delta q)) = f (delta q) := by
  rw [delta, star_word f hself, ← word_reverse]

end Feit.TypeA4LongestWordAdjointR13
