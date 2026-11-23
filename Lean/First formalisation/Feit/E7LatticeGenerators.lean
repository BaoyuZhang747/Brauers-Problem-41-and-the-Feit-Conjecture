import Feit.E7CoordinateLattice

/-! Concrete generators of the scaled parity lattice, in the numbering
of the standard E7 Cartan matrix. These are actual integral vectors, not
an assumed root-datum or group-isogeny interface. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators

def simpleVector : Fin 7 → Vector :=
  ![![0, 0, 0, 0, 0, 2, -2, 0],
    ![-1, -1, -1, -1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 2, -2, 0, 0],
    ![0, 0, 0, 2, -2, 0, 0, 0],
    ![0, 0, 2, -2, 0, 0, 0, 0],
    ![0, 2, -2, 0, 0, 0, 0, 0],
    ![2, -2, 0, 0, 0, 0, 0, 0]]

theorem simpleVector_mem (i : Fin 7) : simpleVector i ∈ e7 := by
  change (∑ j, simpleVector i j) = 0 ∧
    ∀ j, (simpleVector i j : ZMod 2) = (simpleVector i 0 : ZMod 2)
  fin_cases i <;> decide

def simpleRoot (i : Fin 7) : e7 := ⟨simpleVector i, simpleVector_mem i⟩

def combination (c : Fin 7 → ℤ) : e7 := ∑ i, c i • simpleRoot i

@[simp] theorem combination_apply (c : Fin 7 → ℤ) (j : Fin 8) :
    (combination c).1 j = ∑ i, c i * simpleVector i j := by
  simp [combination, simpleRoot]

theorem combination_injective : Function.Injective combination := by
  intro c d h
  have hi (j : Fin 8) := congrArg (fun v : e7 => v.1 j) h
  simp only [combination_apply] at hi
  have h0 := hi ⟨0, by decide⟩
  have h1 := hi ⟨1, by decide⟩
  have h2 := hi ⟨2, by decide⟩
  have h3 := hi ⟨3, by decide⟩
  have h4 := hi ⟨4, by decide⟩
  have h5 := hi ⟨5, by decide⟩
  have h6 := hi ⟨6, by decide⟩
  have h7 := hi ⟨7, by decide⟩
  norm_num [simpleVector, Fin.sum_univ_succ, Fin.succ, Fin.ofNat, Fin.instOfNat, OfNat.ofNat] at h0 h1 h2 h3 h4 h5 h6 h7
  change -c 1 + c 6 * 2 = -d 1 + d 6 * 2 at h0
  change -c 1 + (c 5 * 2 + -(c 6 * 2)) = -d 1 + (d 5 * 2 + -(d 6 * 2)) at h1
  change -c 1 + (c 4 * 2 + -(c 5 * 2)) = -d 1 + (d 4 * 2 + -(d 5 * 2)) at h2
  change -c 1 + (c 3 * 2 + -(c 4 * 2)) = -d 1 + (d 3 * 2 + -(d 4 * 2)) at h3
  change c 1 + (c 2 * 2 + -(c 3 * 2)) = d 1 + (d 2 * 2 + -(d 3 * 2)) at h4
  change c 0 * 2 + (c 1 + -(c 2 * 2)) = d 0 * 2 + (d 1 + -(d 2 * 2)) at h5
  change -(c 0 * 2) + c 1 = -(d 0 * 2) + d 1 at h6
  change c 1 = d 1 at h7
  funext i
  fin_cases i
  all_goals first | change c 0 = d 0 | change c 1 = d 1 | change c 2 = d 2 |
    change c 3 = d 3 | change c 4 = d 4 | change c 5 = d 5 | change c 6 = d 6
  all_goals omega

theorem combination_surjective : Function.Surjective combination := by
  intro v
  let t : ℤ := v.1 ⟨7, by decide⟩
  let u : e7 := v - t • simpleRoot 1
  have hpar : parity u = 0 := by
    change ((v.1 ⟨0, by decide⟩ - t * simpleVector 1 0 : ℤ) : ZMod 2) = 0
    simp only [show simpleVector 1 0 = -1 by rfl, mul_neg_one, sub_neg_eq_add, Int.cast_add]
    have hv := v.2.2 7
    change (v.1 ⟨7, by decide⟩ : ZMod 2) = (v.1 ⟨0, by decide⟩ : ZMod 2) at hv
    change (v.1 ⟨0, by decide⟩ : ZMod 2) + (v.1 ⟨7, by decide⟩ : ZMod 2) = 0
    rw [hv]
    change (v.1 ⟨0, by decide⟩ : ZMod 2) + (v.1 ⟨0, by decide⟩ : ZMod 2) = 0
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have hu : u ∈ inclusion.range := by
    rw [range_eq_kernel]
    exact hpar
  obtain ⟨w, hw⟩ := hu
  have hcoord (i : Fin 8) : 2 * w.1 i = v.1 i - t * simpleVector 1 i := by
    exact congrArg (fun z : e7 => z.1 i) hw
  have hw7 : w.1 ⟨7, by decide⟩ = 0 := by
    have h := hcoord ⟨7, by decide⟩
    change 2 * w.1 ⟨7, by decide⟩ = v.1 ⟨7, by decide⟩ - t * 1 at h
    dsimp only [t] at h
    omega
  have hs : w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩ + w.1 ⟨2, by decide⟩ + w.1 ⟨3, by decide⟩ + w.1 ⟨4, by decide⟩ + w.1 ⟨5, by decide⟩ + w.1 ⟨6, by decide⟩ = 0 := by
    have h := w.2
    change ∑ i, w.1 i = 0 at h
    change w.1 ⟨0, by decide⟩ + (w.1 ⟨1, by decide⟩ + (w.1 ⟨2, by decide⟩ +
      (w.1 ⟨3, by decide⟩ + (w.1 ⟨4, by decide⟩ + (w.1 ⟨5, by decide⟩ +
      (w.1 ⟨6, by decide⟩ + (w.1 ⟨7, by decide⟩ + 0))))))) = 0 at h
    omega
  let c : Fin 7 → ℤ :=
    ![w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩ + w.1 ⟨2, by decide⟩ + w.1 ⟨3, by decide⟩ + w.1 ⟨4, by decide⟩ + w.1 ⟨5, by decide⟩,
      t,
      w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩ + w.1 ⟨2, by decide⟩ + w.1 ⟨3, by decide⟩ + w.1 ⟨4, by decide⟩,
      w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩ + w.1 ⟨2, by decide⟩ + w.1 ⟨3, by decide⟩,
      w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩ + w.1 ⟨2, by decide⟩,
      w.1 ⟨0, by decide⟩ + w.1 ⟨1, by decide⟩,
      w.1 ⟨0, by decide⟩]
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext i
  have h := hcoord i
  rw [combination_apply]
  fin_cases i <;> norm_num [c, simpleVector, Fin.sum_univ_succ, Fin.succ, Fin.ofNat, Fin.instOfNat, OfNat.ofNat] at * <;> linarith

theorem exists_unique_coordinates (v : e7) : ∃! c, combination c = v := by
  obtain ⟨c, hc⟩ := combination_surjective v
  exact ⟨c, hc, fun d hd => combination_injective (hd.trans hc.symm)⟩

def coordinateCartan : Matrix (Fin 7) (Fin 7) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0;
     0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, -1, 2]

theorem simple_gram (i j : Fin 7) :
    (∑ k, simpleVector i k * simpleVector j k) = 4 * coordinateCartan i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem simple_squared_length (i : Fin 7) :
    (∑ k, simpleVector i k * simpleVector i k) = 8 := by
  rw [simple_gram]
  fin_cases i <;> decide

end Feit.E7CoordinateLattice
