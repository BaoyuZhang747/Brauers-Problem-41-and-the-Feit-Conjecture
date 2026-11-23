import Feit.TypeA4PairWeylReducedSublistR23
import Feit.TypeA4PairAdjacentWeylBraidR22
import Feit.TypeA4PairOrthogonalWeylCommutationR22
import Feit.InvolutionParabolicMinimumR17
import Feit.InvolutionReducedPairWordsR17

/-! The two-descent element of each actual simple pair is its alternating
longest word. Global lengths come from the original root signs, not from a
supplied Coxeter presentation. Only pair words of length at most three occur. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWeylPairLongestR25
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21 TypeA4PairActualWeylR21
open TypeA4PairRootStringsR21
open TypeA4PairSimpleRootGeometryR22 TypeA4PairWeylRootSignsR23
open TypeA4PairWeylMinimumLengthR23 TypeA4PairWeylReducedSublistR23
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open InvolutionParabolicMinimumR17 InvolutionReducedPairWordsR17

local notation "H" => generated simpleWeyl
local notation "len" => length simpleWeyl simple_square
local notation "si" => wordElement simpleWeyl
local notation "alt" => CoxeterSystem.alternatingWord

def pairLength (i j : Fin 8) : ℕ :=
  if i = j then 1 else if pairingHom (basisRoot i).val (basisRoot j).val = 0 then 2 else 3

theorem pairLength_symm (i j : Fin 8) : pairLength j i = pairLength i j := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [pairLength, pairLength, if_neg (Ne.symm hij), if_neg hij,
      pairingHom_symmetric (basisRoot j).val (basisRoot i).val]

theorem simpleWeyl_commute (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = 0) :
    simpleWeyl i * simpleWeyl j = simpleWeyl j * simpleWeyl i := by
  apply weight_injective
  simp only [map_mul, weight_simpleWeyl]
  apply LinearEquiv.ext
  intro x
  exact TypeA4PairOrthogonalWeylCommutationR22.simpleReflection_commute i j hc x

theorem simpleWeyl_braid (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    simpleWeyl i * simpleWeyl j * simpleWeyl i =
      simpleWeyl j * simpleWeyl i * simpleWeyl j := by
  apply weight_injective
  simp only [map_mul, weight_simpleWeyl]
  apply LinearEquiv.ext
  intro x
  exact TypeA4PairAdjacentWeylBraidR22.simpleReflection_braid i j hc x

theorem alternating_collision (i j : Fin 8) (hij : i ≠ j) :
    si (alt i j (pairLength i j)) = si (alt j i (pairLength i j)) := by
  apply Subtype.ext
  rcases simple_pairing_cases i j hij with hc | hc
  · simpa [pairLength, hij, hc, CoxeterSystem.alternatingWord, wordElement,
      wordProd] using simpleWeyl_commute i j hc
  · have hc0 : pairingHom (basisRoot i).val (basisRoot j).val ≠ 0 := by omega
    simpa [pairLength, hij, hc0, CoxeterSystem.alternatingWord, wordElement,
      wordProd, mul_assoc] using (simpleWeyl_braid i j hc).symm

theorem singleton_length (i : Fin 8) : len (si [i]) = 1 := by
  have hp : Positive (datum.weylGroupToPerm (1 : datum.weylGroup) (basisRoot i)) := by
    simpa only [map_one, Equiv.Perm.one_apply] using positive_simple i
  have h := positive_step_exact (1 : H) i hp
  rw [one_mul, (length_eq_zero_iff simpleWeyl simple_square 1).mpr rfl, zero_add] at h
  exact h

theorem pair_word_length (i j : Fin 8) (hij : i ≠ j) : len (si [i, j]) = 2 := by
  have hp : Positive (datum.weylGroupToPerm (si [i]).val (basisRoot j)) := by
    rw [simpleElement_val]
    exact simple_reflection_positive i (basisRoot j) (positive_simple j)
      (simple_ne j i hij.symm)
  change len (si ([i] ++ [j])) = 2
  rw [wordElement_append, positive_step_exact (si [i]) j hp, singleton_length]

theorem adjacent_pair_root (i j : Fin 8)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    datum.weylGroupToPerm (simpleWeyl i * simpleWeyl j) (basisRoot i) = basisRoot j := by
  rw [map_mul, Equiv.Perm.mul_apply]
  change reflectionPerm (basisRoot i) (reflectionPerm (basisRoot j) (basisRoot i)) = _
  have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
    (pairingHom_symmetric _ _).trans hc
  apply Subtype.ext
  change ((basisRoot i).val - pairingHom (basisRoot j).val (basisRoot i).val •
      (basisRoot j).val) - pairingHom (basisRoot i).val
      ((basisRoot i).val - pairingHom (basisRoot j).val (basisRoot i).val •
        (basisRoot j).val) • (basisRoot i).val = (basisRoot j).val
  simp only [hji, map_sub, map_zsmul, root_pairing_self, hc, Int.zsmul_eq_mul]
  module

theorem adjacent_word_length (i j : Fin 8) (hij : i ≠ j)
    (hc : pairingHom (basisRoot i).val (basisRoot j).val = -1) :
    len (si [i, j, i]) = 3 := by
  have hv : (si [i, j]).val = simpleWeyl i * simpleWeyl j := by
    simp only [wordElement, wordProd, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
  have hp : Positive (datum.weylGroupToPerm (si [i, j]).val (basisRoot i)) := by
    rw [hv, adjacent_pair_root i j hc]
    exact positive_simple j
  change len (si ([i, j] ++ [i])) = 3
  rw [wordElement_append, positive_step_exact (si [i, j]) i hp, pair_word_length i j hij]

/- The following two private proofs are extracted from the internally generic
helpers in CarterGammaAlternatingBoundsR17. No C/hBN-specialized theorem is
used: only literal word multiplication, the actual minimum and a collision. -/
private theorem not_reduced_after_collision {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1) (q r : B) (k : ℕ)
    (hc : wordElement s (alt q r (k + 1)) = wordElement s (alt r q (k + 1))) :
    ¬ IsReduced s hsq (alt q r (k + 2)) := by
  have he : wordElement s (alt q r (k + 2)) = wordElement s (alt r q k) := by
    calc
      _ = wordElement s (alt r q (k + 1)) * wordElement s [r] := by
        rw [show k + 2 = (k + 1) + 1 by omega,
          CoxeterSystem.alternatingWord_succ, List.concat_eq_append, wordElement_append]
      _ = wordElement s (alt q r (k + 1)) * wordElement s [r] := by rw [← hc]
      _ = wordElement s (alt r q k) := by
        apply Subtype.ext
        change wordProd s (alt q r (k + 1)) * wordProd s [r] = wordProd s (alt r q k)
        simp only [CoxeterSystem.alternatingWord_succ, wordProd, List.map_concat,
          List.prod_concat, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
        rw [mul_assoc, hsq, mul_one]
  intro hred
  have hle := length_word_le s hsq (alt r q k)
  rw [← he, hred, CoxeterSystem.length_alternatingWord,
    CoxeterSystem.length_alternatingWord] at hle
  omega

private theorem reduced_alternating_suffix {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1) (q r : B) (n k : ℕ)
    (hk : k ≤ n) (hred : IsReduced s hsq (alt q r n)) :
    IsReduced s hsq (alt q r k) := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    exact hred
  | succ n ih =>
    by_cases hk' : k ≤ n
    · have ht : IsReduced s hsq (alt q r n) := by
        rw [CoxeterSystem.alternatingWord_succ'] at hred
        exact (reduced_append_parts s hsq [if Even n then r else q]
          (alt q r n) hred).2.1
      exact ih k hk' ht
    · have hk0 : k = n + 1 := by omega
      subst k
      exact hred

theorem reduced_alternating_bound (i j : Fin 8) (hij : i ≠ j) (n : ℕ)
    (hred : IsReduced simpleWeyl simple_square (alt i j n)) : n ≤ pairLength i j := by
  have hm : 0 < pairLength i j := by unfold pairLength; split_ifs <;> omega
  obtain ⟨k, hk⟩ : ∃ k, pairLength i j = k + 1 := ⟨pairLength i j - 1, by omega⟩
  have hc := alternating_collision i j hij
  rw [hk] at hc
  by_contra hn
  have hsuffix := reduced_alternating_suffix simpleWeyl simple_square i j n (k + 2)
    (by omega) hred
  exact not_reduced_after_collision simpleWeyl simple_square i j k hc hsuffix

private theorem two_descents_length (i j : Fin 8) (hij : i ≠ j) (n : ℕ)
    (hlen : len (si (alt i j n)) = n)
    (hi : len (si [i] * si (alt i j n)) < len (si (alt i j n)))
    (hj : len (si [j] * si (alt i j n)) < len (si (alt i j n))) :
    n = pairLength i j := by
  have hred : IsReduced simpleWeyl simple_square (alt i j n) := by
    simpa only [InvolutionReducedWordsR17.IsReduced, CoxeterSystem.length_alternatingWord] using hlen
  have hle := reduced_alternating_bound i j hij n hred
  have hm : pairLength i j ≤ 3 := by unfold pairLength; split_ifs <;> omega
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · rw [hlen] at hi
    omega
  · change len (si [i] * si [j]) < len (si [j]) at hi
    have ht := pair_word_length i j hij
    change len (si ([i] ++ [j])) = 2 at ht
    rw [wordElement_append] at ht
    change len (si [j]) = 1 at hlen
    omega
  · rcases simple_pairing_cases i j hij with hc | hc
    · simp only [pairLength, if_neg hij, if_pos hc]
    · have hji : pairingHom (basisRoot j).val (basisRoot i).val = -1 :=
        (pairingHom_symmetric _ _).trans hc
      have ht := adjacent_word_length j i hij.symm hji
      change len (si ([j] ++ [i, j])) = 3 at ht
      rw [wordElement_append] at ht
      change len (si [j] * si [i, j]) < len (si [i, j]) at hj
      change len (si [i, j]) = 2 at hlen
      omega
  · omega

/- Only the final parabolic assembly is abstracted: all inputs are proved
above for the actual integral simple system. This avoids elaborating its
native equality transports inside the concrete matrix/root carrier. -/
private theorem pair_two_descents_of_lengths {B W : Type*} [Group W]
    (s : B → W) (hsq : ∀ i, s i * s i = 1)
    (hsub : ∀ a : List B, ∃ b : List B, b.Sublist a ∧
      wordElement s b = wordElement s a ∧ IsReduced s hsq b)
    (m : B → B → ℕ) (hsym : ∀ i j, m j i = m i j)
    (hcollision : ∀ i j, i ≠ j →
      wordElement s (alt i j (m i j)) = wordElement s (alt j i (m i j)))
    (hbound : ∀ i j, i ≠ j → ∀ n,
      length s hsq (wordElement s (alt i j n)) = n →
      length s hsq (wordElement s [i] * wordElement s (alt i j n)) <
        length s hsq (wordElement s (alt i j n)) →
      length s hsq (wordElement s [j] * wordElement s (alt i j n)) <
        length s hsq (wordElement s (alt i j n)) → n = m i j)
    (i j : B) (hij : i ≠ j) (v : generated s)
    (hv : v ∈ parabolic s ({i, j} : Set B))
    (hi : length s hsq (wordElement s [i] * v) < length s hsq v)
    (hj : length s hsq (wordElement s [j] * v) < length s hsq v) :
    v = wordElement s (alt i j (m i j)) ∧
      v = wordElement s (alt j i (m i j)) ∧ length s hsq v = m i j := by
  obtain ⟨a, ha, he, hred⟩ := exists_reduced_parabolic_word s hsq
    hsub ({i, j} : Set B) v hv
  have hmem : ∀ x ∈ a, x = i ∨ x = j := by
    intro x hx
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ha x hx
  have hlen : length s hsq v = a.length := by
    rw [← he]
    exact hred
  rcases reduced_pair_eq_alternating s hsq i j a hmem hred with h | h
  · have heq : v = wordElement s (alt i j a.length) := he.symm.trans (congrArg (wordElement s) h)
    have hn : a.length = m i j :=
      hbound i j hij a.length (heq ▸ hlen) (heq ▸ hi) (heq ▸ hj)
    have hvi : v = wordElement s (alt i j (m i j)) :=
      heq.trans (congrArg (fun m => wordElement s (alt i j m)) hn)
    exact ⟨hvi, hvi.trans (hcollision i j hij), hlen.trans hn⟩
  · have heq : v = wordElement s (alt j i a.length) := he.symm.trans (congrArg (wordElement s) h)
    have hn : a.length = m j i :=
      hbound j i hij.symm a.length (heq ▸ hlen) (heq ▸ hj) (heq ▸ hi)
    have hn' := hn.trans (hsym i j)
    have hvj : v = wordElement s (alt j i (m i j)) :=
      heq.trans (congrArg (fun m => wordElement s (alt j i m)) hn')
    exact ⟨hvj.trans (hcollision i j hij).symm, hvj, hlen.trans hn'⟩

theorem pair_two_descents (i j : Fin 8) (hij : i ≠ j) (v : H)
    (hv : v ∈ parabolic simpleWeyl ({i, j} : Set (Fin 8)))
    (hi : len (si [i] * v) < len v) (hj : len (si [j] * v) < len v) :
    v = si (alt i j (pairLength i j)) ∧
      v = si (alt j i (pairLength i j)) ∧ len v = pairLength i j := by
  exact pair_two_descents_of_lengths simpleWeyl simple_square exists_reduced_sublist
    pairLength pairLength_symm alternating_collision two_descents_length i j hij v hv hi hj

end Feit.TypeA4PairWeylPairLongestR25
