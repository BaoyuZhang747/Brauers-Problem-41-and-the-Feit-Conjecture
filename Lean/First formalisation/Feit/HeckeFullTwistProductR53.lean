import Feit.HeckeJucysMurphyNormalizationR43
import Mathlib.Data.List.OfFn

/-! The all-rank product deduction for the same evaluated Hecke words.
The two reduced longest-word factorizations and individual Murphy commutation
are explicit premises. The full-twist product is proved by induction. -/
namespace Feit.HeckeFullTwistProductR53
open HeckeJucysMurphyNormalizationR43

variable {A : Type*} [Ring A]

def asc (T : ℕ → A) (n : ℕ) : A := ((List.range n).map T).prod
def desc (T : ℕ → A) (n : ℕ) : A := ((List.range n).reverse.map T).prod
def longestWord (T : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => asc T n * longestWord T n

theorem asc_succ (T : ℕ → A) (n : ℕ) : asc T (n+1) = asc T n * T n := by
  simp [asc, List.range_succ, List.map_append, List.prod_append]

theorem desc_succ (T : ℕ → A) (n : ℕ) : desc T (n+1) = T n * desc T n := by
  simp [desc, List.range_succ, List.reverse_append, List.map_append, List.prod_append]

theorem murphyWord_desc_asc (T : ℕ → A) (n : ℕ) :
    murphyWord T n = desc T n * asc T n := by
  induction n with
  | zero => simp [murphyWord, desc, asc]
  | succ n ih => rw [murphyWord, ih, desc_succ, asc_succ]; simp only [mul_assoc]

theorem commute_asc (T : ℕ → A) (x : A) (n : ℕ)
    (h : ∀ i < n, Commute x (T i)) : Commute x (asc T n) := by
  induction n with
  | zero => simp [asc]
  | succ n ih =>
    rw [asc_succ]
    exact (ih (fun i hi => h i (by omega))).mul_right (h n (by omega))

theorem commute_longest (T : ℕ → A) (x : A) (n : ℕ)
    (h : ∀ i, i + 1 < n → Commute x (T i)) : Commute x (longestWord T n) := by
  induction n with
  | zero => simp [longestWord]
  | succ n ih =>
    change Commute x (asc T n * longestWord T n)
    exact (commute_asc T x n (fun i hi => h i (by omega))).mul_right
      (ih (fun i hi => h i (by omega)))

theorem longest_square_product (T : ℕ → A) (n : ℕ)
    (hright : ∀ k < n, longestWord T (k+1) = longestWord T k * desc T k)
    (hcomm : ∀ k < n, Commute (longestWord T k) (murphyWord T k)) :
    longestWord T n ^ 2 = (List.ofFn (fun k : Fin n => murphyWord T k.val)).prod := by
  induction n with
  | zero => simp [longestWord]
  | succ n ih =>
    have hs := ih (fun k hk => hright k (by omega)) (fun k hk => hcomm k (by omega))
    calc
      longestWord T (n+1) ^ 2 =
          (longestWord T n * desc T n) * (asc T n * longestWord T n) :=
        by
          rw [pow_two]
          exact congrArg₂ (fun a b : A => a * b) (hright n (by omega)) rfl
      _ = (longestWord T n * murphyWord T n) * longestWord T n := by
        rw [murphyWord_desc_asc]; simp only [mul_assoc]
      _ = (longestWord T n * longestWord T n) * murphyWord T n := by
        rw [mul_assoc, (hcomm n (by omega)).eq.symm, ← mul_assoc]
      _ = (List.ofFn (fun k : Fin n => murphyWord T k.val)).prod * murphyWord T n := by
        rw [← pow_two, hs]
      _ = (List.ofFn (fun k : Fin (n+1) => murphyWord T k.val)).prod := by
        rw [List.ofFn_succ']; simp

theorem longest_square_product_of_generator_commute (T : ℕ → A) (n : ℕ)
    (hright : ∀ k < n, longestWord T (k+1) = longestWord T k * desc T k)
    (hcomm : ∀ k < n, ∀ i, i+1 < k → Commute (murphyWord T k) (T i)) :
    longestWord T n ^ 2 = (List.ofFn (fun k : Fin n => murphyWord T k.val)).prod :=
  longest_square_product T n hright (fun k hk =>
    (commute_longest T (murphyWord T k) k (hcomm k hk)).symm)

end Feit.HeckeFullTwistProductR53
