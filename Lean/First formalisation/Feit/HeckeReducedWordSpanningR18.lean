import Feit.CoxeterHeckePresentationR2
import Feit.InvolutionReducedWordsR17

/-! The literal Hecke quotient is spanned by any chosen reduced representatives
when the actual word minimum changes by one under a simple step and reduced
representatives have equal Hecke values. These two intermediate facts are
discharged by the actual sign and word-equivalence theorems at the caller. -/
noncomputable section
namespace Feit.HeckeReducedWordSpanningR18
open InvolutionWordLengthR17 InvolutionReducedWordsR17
open CoxeterHeckePresentationR2

variable {B W : Type*} [Group W]
  (R : Type*) [CommRing R] (M : CoxeterMatrix B) (q : B → R)
  (s : B → W) (hsq : ∀ i, s i * s i = 1)
  (reduced : generated s → List B)
  (hword : ∀ w, wordElement s (reduced w) = w)
  (hred : ∀ w, IsReduced s hsq (reduced w))

def reducedValue (w : generated s) : Algebra R M q :=
  word (generator R M q) (reduced w)

def reducedSpan : Submodule R (Algebra R M q) :=
  Submodule.span R (Set.range (reducedValue R M q s reduced))

private theorem wordElement_cons (i : B) (a : List B) :
    wordElement s (i :: a) = wordElement s [i] * wordElement s a := by
  simpa only [List.singleton_append] using wordElement_append s [i] a

include hsq in
private theorem simple_double_left (i : B) (w : generated s) :
    wordElement s [i] * (wordElement s [i] * w) = w := by
  apply Subtype.ext
  change (s i * 1) * ((s i * 1) * w.val) = w.val
  simp only [mul_one, ← mul_assoc, hsq i, one_mul]

include hword hred in
theorem reducedValue_one : reducedValue R M q s reduced 1 = 1 := by
  have hr := hred (1 : generated s)
  change length s hsq (wordElement s (reduced 1)) = (reduced 1).length at hr
  rw [hword] at hr
  have hz := (length_eq_zero_iff s hsq (1 : generated s)).mpr rfl
  have he : reduced 1 = [] := List.length_eq_zero_iff.mp (hr.symm.trans hz)
  simp only [reducedValue, he, word_nil]

variable
  (hstep : ∀ (i : B) (w : generated s),
    length s hsq (wordElement s [i] * w) = length s hsq w + 1 ∨
      length s hsq (wordElement s [i] * w) + 1 = length s hsq w)
  (hredEval : ∀ (a b : List B), IsReduced s hsq a → IsReduced s hsq b →
    wordElement s a = wordElement s b →
      word (generator R M q) a = word (generator R M q) b)

include hword hred hstep hredEval

theorem generator_mul_reducedValue_mem (i : B) (w : generated s) :
    generator R M q i * reducedValue R M q s reduced w ∈
      reducedSpan R M q s reduced := by
  let L := reducedSpan R M q s reduced
  have hmem (v : generated s) : reducedValue R M q s reduced v ∈ L :=
    Submodule.subset_span (Set.mem_range_self v)
  have hlen (v : generated s) : (reduced v).length = length s hsq v := by
    have hv := hred v
    change length s hsq (wordElement s (reduced v)) = (reduced v).length at hv
    rw [hword] at hv
    exact hv.symm
  rcases hstep i w with hup | hdown
  · have hi : IsReduced s hsq (i :: reduced w) := by
      change length s hsq (wordElement s (i :: reduced w)) = (i :: reduced w).length
      rw [wordElement_cons, hword, List.length_cons, hlen]
      exact hup
    have hv := hredEval (i :: reduced w)
      (reduced (wordElement s [i] * w)) hi (hred _)
      ((wordElement_cons s i (reduced w)).trans
        ((congrArg (fun v : generated s => wordElement s [i] * v) (hword w)).trans
          (hword _).symm))
    change generator R M q i * reducedValue R M q s reduced w =
      reducedValue R M q s reduced (wordElement s [i] * w) at hv
    rw [hv]
    exact hmem _
  · let v := wordElement s [i] * w
    have hcons : wordElement s (i :: reduced v) = w := by
      rw [wordElement_cons, hword]
      exact simple_double_left s hsq i w
    have hi : IsReduced s hsq (i :: reduced v) := by
      change length s hsq (wordElement s (i :: reduced v)) = (i :: reduced v).length
      rw [hcons, List.length_cons, hlen]
      exact hdown.symm
    have hv := hredEval (reduced w) (i :: reduced v) (hred w) hi
      ((hword w).trans hcons.symm)
    change reducedValue R M q s reduced w =
      generator R M q i * reducedValue R M q s reduced v at hv
    have hp : generator R M q i * reducedValue R M q s reduced w =
        (q i - 1) • reducedValue R M q s reduced w +
          q i • reducedValue R M q s reduced v := by
      calc
        _ = generator R M q i *
            (generator R M q i * reducedValue R M q s reduced v) := by rw [← hv]
        _ = (generator R M q i * generator R M q i) *
            reducedValue R M q s reduced v := (mul_assoc _ _ _).symm
        _ = (algebraMap R (Algebra R M q) (q i) - 1) *
            reducedValue R M q s reduced w +
            algebraMap R (Algebra R M q) (q i) * reducedValue R M q s reduced v := by
          rw [generator_sq, add_mul, mul_assoc, ← hv]
        _ = _ := by simp only [_root_.Algebra.smul_def, map_sub, map_one]
    rw [hp]
    exact L.add_mem (L.smul_mem _ (hmem w)) (L.smul_mem _ (hmem v))

theorem generator_mul_mem (i : B) (x : Algebra R M q)
    (hx : x ∈ reducedSpan R M q s reduced) :
    generator R M q i * x ∈ reducedSpan R M q s reduced := by
  change x ∈ Submodule.span R (Set.range (reducedValue R M q s reduced)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact generator_mul_reducedValue_mem R M q s hsq reduced hword hred hstep hredEval i w
  | zero => simpa only [mul_zero] using (reducedSpan R M q s reduced).zero_mem
  | add x y hx hy ihx ihy =>
    simpa only [mul_add] using (reducedSpan R M q s reduced).add_mem ihx ihy
  | smul c x hx ih =>
    simpa only [_root_.Algebra.mul_smul_comm] using
      (reducedSpan R M q s reduced).smul_mem c ih

theorem span_reduced_eq_top : reducedSpan R M q s reduced = ⊤ := by
  let L := reducedSpan R M q s reduced
  have hone : (1 : Algebra R M q) ∈ L := by
    rw [← reducedValue_one R M q s hsq reduced hword hred]
    exact Submodule.subset_span (Set.mem_range_self 1)
  have hmul (a : Algebra R M q) : ∀ y, y ∈ L → a * y ∈ L := by
    refine generator_induction R M q
      (P := fun b => ∀ y, y ∈ L → b * y ∈ L) ?_ ?_ ?_ ?_ a
    · intro c y hy
      simpa only [← _root_.Algebra.smul_def] using L.smul_mem c hy
    · intro i y hy
      exact generator_mul_mem R M q s hsq reduced hword hred hstep hredEval i y hy
    · intro a b ha hb y hy
      simpa only [add_mul] using L.add_mem (ha y hy) (hb y hy)
    · intro a b ha hb y hy
      simpa only [mul_assoc] using ha (b * y) (hb y hy)
  apply top_unique
  intro x _
  simpa only [mul_one] using hmul x 1 hone

end Feit.HeckeReducedWordSpanningR18
