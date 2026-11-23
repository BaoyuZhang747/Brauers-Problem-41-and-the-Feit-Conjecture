import Feit.CarterThetaWordInductionR14
import Mathlib.GroupTheory.Coxeter.Length

/-! Length certificates for finite galleries in the actual Coxeter group.
Factors are arbitrary group elements, so no relative wall is declared simple
or involutive. The total reduced-gallery equality is an internal certificate;
its construction from associated Levi subsets is a separate geometric task. -/
noncomputable section
open scoped BigOperators
namespace Feit.CoxeterGalleryCertificatesR14
open CarterThetaWordInductionR14

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W)

theorem representativeWord_add (n : ℕ → W) (j k : ℕ) :
    representativeWord n (j + k) =
      representativeWord (fun i => n (j + i)) k * representativeWord n j := by
  induction k with
  | zero => simp only [Nat.add_zero, representativeWord, one_mul]
  | succ k ih =>
    change n (j + k) * representativeWord n (j + k) =
      (n (j + k) * representativeWord (fun i => n (j + i)) k) * representativeWord n j
    rw [ih, mul_assoc]

theorem length_representativeWord_le (n : ℕ → W) (k : ℕ) :
    cs.length (representativeWord n k) ≤ ∑ j ∈ Finset.range k, cs.length (n j) := by
  induction k with
  | zero => simp only [representativeWord, cs.length_one, Finset.range_zero, Finset.sum_empty, le_refl]
  | succ k ih =>
    calc
      cs.length (representativeWord n (k + 1))
          ≤ cs.length (n k) + cs.length (representativeWord n k) := cs.length_mul_le _ _
      _ ≤ cs.length (n k) + ∑ j ∈ Finset.range k, cs.length (n j) := Nat.add_le_add_left ih _
      _ = ∑ j ∈ Finset.range (k + 1), cs.length (n j) := by
        rw [Finset.sum_range_succ, Nat.add_comm]

theorem length_prefix_eq (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, cs.length (n j)) :
    ∀ j ≤ k, cs.length (representativeWord n j) =
      ∑ i ∈ Finset.range j, cs.length (n i) := by
  revert htotal
  induction k with
  | zero =>
    intro htotal j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact htotal
  | succ k ih =>
    intro htotal j hj
    have hbound := cs.length_mul_le (n k) (representativeWord n k)
    have hle := length_representativeWord_le cs n k
    have hlast := htotal
    simp only [representativeWord, Finset.sum_range_succ] at hlast
    have hprev : cs.length (representativeWord n k) =
        ∑ i ∈ Finset.range k, cs.length (n i) := by omega
    by_cases he : j = k + 1
    · subst j
      exact htotal
    · exact ih hprev j (by omega)

theorem length_step_eq (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ j ∈ Finset.range k, cs.length (n j)) (j : ℕ) (hj : j < k) :
    cs.length (representativeWord n (j + 1)) =
      cs.length (n j) + cs.length (representativeWord n j) := by
  rw [length_prefix_eq cs n k htotal (j + 1) hj,
    length_prefix_eq cs n k htotal j (Nat.le_of_lt hj), Finset.sum_range_succ,
    Nat.add_comm]

theorem length_segment_prefix_eq (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, cs.length (n i)) (j : ℕ) (hj : j ≤ k) :
    cs.length (representativeWord n k) =
      cs.length (representativeWord (fun i => n (j + i)) (k - j)) +
        cs.length (representativeWord n j) := by
  have hjk : j + (k - j) = k := Nat.add_sub_of_le hj
  have hprod : representativeWord n k =
      representativeWord (fun i => n (j + i)) (k - j) * representativeWord n j := by
    simpa only [hjk] using representativeWord_add n j (k - j)
  have hsum : (∑ i ∈ Finset.range k, cs.length (n i)) =
      (∑ i ∈ Finset.range j, cs.length (n i)) +
        ∑ i ∈ Finset.range (k - j), cs.length (n (j + i)) := by
    simpa only [hjk] using Finset.sum_range_add (fun i => cs.length (n i)) j (k - j)
  have hp := length_prefix_eq cs n k htotal j hj
  have hs := length_representativeWord_le cs (fun i => n (j + i)) (k - j)
  have hm := cs.length_mul_le
    (representativeWord (fun i => n (j + i)) (k - j)) (representativeWord n j)
  rw [hprod, hsum] at htotal
  rw [hprod]
  omega

theorem right_length_decrease_of_additive (u v r : W)
    (huv : cs.length (u * v) = cs.length u + cs.length v)
    (hv : cs.length (v * r) < cs.length v) :
    cs.length ((u * v) * r) < cs.length (u * v) := by
  calc
    cs.length ((u * v) * r) = cs.length (u * (v * r)) := by rw [mul_assoc]
    _ ≤ cs.length u + cs.length (v * r) := cs.length_mul_le _ _
    _ < cs.length u + cs.length v := Nat.add_lt_add_left hv _
    _ = cs.length (u * v) := huv.symm

theorem prefix_right_length_decrease (n : ℕ → W) (k : ℕ)
    (htotal : cs.length (representativeWord n k) =
      ∑ i ∈ Finset.range k, cs.length (n i)) (j : ℕ) (hj : j ≤ k) (r : W)
    (hdrop : cs.length (representativeWord n j * r) < cs.length (representativeWord n j)) :
    cs.length (representativeWord n k * r) < cs.length (representativeWord n k) := by
  have hjk : j + (k - j) = k := Nat.add_sub_of_le hj
  have hprod : representativeWord n k =
      representativeWord (fun i => n (j + i)) (k - j) * representativeWord n j := by
    simpa only [hjk] using representativeWord_add n j (k - j)
  have hlen := length_segment_prefix_eq cs n k htotal j hj
  rw [hprod] at hlen ⊢
  exact right_length_decrease_of_additive cs _ _ r hlen hdrop

end Feit.CoxeterGalleryCertificatesR14
