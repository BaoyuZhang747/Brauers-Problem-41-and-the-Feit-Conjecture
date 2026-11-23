import Feit.InvolutionParabolicMinimumR17
import Feit.ReducedWordEvaluationR17

/-! A common reduced suffix gives the local braid-prefix diamond once the
two-descent element in each pair parabolic is the alternating longest word.
The actual Gamma instance supplies the reduced-sublist and pair facts. -/
noncomputable section
open scoped Classical
namespace Feit.InvolutionParabolicDiamondR18
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open InvolutionParabolicMinimumR17 ReducedWordEvaluationR17

variable {B W V : Type*} [Group W] [Monoid V]
  (s : B → W) (hsq : ∀ i, s i * s i = 1) (t : B → V)

theorem braidPrefixDiamond
    (hsub : ∀ a : List B, ∃ b : List B, b.Sublist a ∧
      wordElement s b = wordElement s a ∧ IsReduced s hsq b)
    (m : B → B → ℕ)
    (hpair : ∀ i j : B, i ≠ j → ∀ v : generated s,
      v ∈ parabolic s ({i, j} : Set B) →
      length s hsq (wordElement s [i] * v) < length s hsq v →
      length s hsq (wordElement s [j] * v) < length s hsq v →
      v = wordElement s (CoxeterSystem.alternatingWord i j (m i j)) ∧
      v = wordElement s (CoxeterSystem.alternatingWord j i (m i j)) ∧
      length s hsq v = m i j)
    (hbraid : ∀ i j : B, i ≠ j →
      eval t (CoxeterSystem.alternatingWord i j (m i j)) =
        eval t (CoxeterSystem.alternatingWord j i (m i j))) :
    BraidPrefixDiamond s hsq t := by
  intro i j a b hij ha hb he
  let w := wordElement s (i :: a)
  have hiw : wordElement s (i :: a) = w := rfl
  have hjw : wordElement s (j :: b) = w := he.symm
  have hdesc : ∀ k d, IsReduced s hsq (k :: d) →
      wordElement s (k :: d) = w →
      length s hsq (wordElement s [k] * w) < length s hsq w := by
    intro k d hd hdw
    have hsq' : wordElement s [k] * wordElement s [k] = 1 := by
      apply Subtype.ext
      simpa [wordElement, wordProd] using hsq k
    have hcancel : wordElement s [k] * w = wordElement s d := by
      rw [← hdw]
      change wordElement s [k] * wordElement s ([k] ++ d) = _
      rw [wordElement_append, ← mul_assoc, hsq', one_mul]
    change length s hsq (wordElement s (k :: d)) = (k :: d).length at hd
    rw [hdw, List.length_cons] at hd
    have hbound := length_word_le s hsq d
    rw [hcancel]
    omega
  obtain ⟨v, x, hv, hw, _, hadd⟩ :=
    exists_minimal_decomposition s hsq hsub ({i, j} : Set B) w
  have hdrop : ∀ k ∈ ({i, j} : Set B),
      length s hsq (wordElement s [k] * w) < length s hsq w →
      length s hsq (wordElement s [k] * v) < length s hsq v := by
    intro k hk hkdrop
    have hkp : wordElement s [k] ∈ parabolic s ({i, j} : Set B) :=
      Subgroup.subset_closure ⟨k, hk, rfl⟩
    have hl := hadd (wordElement s [k] * v)
      ((parabolic s ({i, j} : Set B)).mul_mem hkp hv)
    have hr := hadd v hv
    rw [hw, ← mul_assoc, hl, hr] at hkdrop
    omega
  have hdi := hdrop i (by simp) (hdesc i a ha hiw)
  have hdj := hdrop j (by simp) (hdesc j b hb hjw)
  obtain ⟨hvi, hvj, hlen⟩ := hpair i j hij v hv hdi hdj
  obtain ⟨c, hc, hclen⟩ := exists_reduced s hsq x
  have hcReduced : IsReduced s hsq c := by
    change length s hsq (wordElement s c) = c.length
    rw [hc, hclen]
  have hprefix : ∀ p : List B, wordElement s p = v → p.length = m i j →
      w = wordElement s (p ++ c) ∧ IsReduced s hsq (p ++ c) := by
    intro p hp hplen
    have hpReduced : IsReduced s hsq p := by
      change length s hsq (wordElement s p) = p.length
      rw [hp, hlen, hplen]
    refine ⟨?_, (reduced_append_iff s hsq p c).mpr ⟨hpReduced, hcReduced, ?_⟩⟩
    · rw [wordElement_append, hp, hc, hw]
    · simpa only [hp, hc] using hadd v hv
  have hpi := hprefix (CoxeterSystem.alternatingWord i j (m i j))
    hvi.symm (CoxeterSystem.length_alternatingWord i j (m i j))
  have hpj := hprefix (CoxeterSystem.alternatingWord j i (m i j))
    hvj.symm (CoxeterSystem.length_alternatingWord j i (m i j))
  have hbij := hbraid i j hij
  let n := m i j - 1
  have hn : m i j = n + 1 := by
    dsimp [n]
    omega
  by_cases hnEven : Even n
  · refine ⟨CoxeterSystem.alternatingWord j i n,
      CoxeterSystem.alternatingWord i j n, c, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_pos hnEven] using hiw.trans hpj.1
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_pos hnEven] using hpj.2
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_pos hnEven] using hjw.trans hpi.1
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_pos hnEven] using hpi.2
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_pos hnEven] using hbij.symm
  · refine ⟨CoxeterSystem.alternatingWord i j n,
      CoxeterSystem.alternatingWord j i n, c, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_neg hnEven] using hiw.trans hpi.1
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_neg hnEven] using hpi.2
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_neg hnEven] using hjw.trans hpj.1
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_neg hnEven] using hpj.2
    · simpa only [hn, CoxeterSystem.alternatingWord_succ', if_neg hnEven] using hbij

end Feit.InvolutionParabolicDiamondR18
