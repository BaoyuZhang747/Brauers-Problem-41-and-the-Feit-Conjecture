import Feit.TypeA4LatticeCoordinateMinimumR20

/-! The norm-two vectors in the original sum-zero integer coordinates are
exactly the literal type-A coroots. The sharp coordinate minimum controls
the proof; no finite enumeration or root-system recognition is assumed. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4RootCoordinatesR20
open TypeADiagonalLatticesR8 TypeA4LatticeCoordinateMinimumR20

private theorem sum_sq_add_single (a : Fin 5 → ℤ) (j : Fin 5) :
    (∑ i, ((a + (Pi.single j 1 : Fin 5 → ℤ)) i) ^ 2) = (∑ i, (a i) ^ 2) + 2 * a j + 1 := by
  have hp (i : Fin 5) :
      ((a + (Pi.single j 1 : Fin 5 → ℤ)) i) ^ 2 =
        (a i) ^ 2 + (if i = j then 2 * a j + 1 else 0) := by
    by_cases h : i = j
    · subst i
      simp only [Pi.add_apply, Pi.single_apply, if_true]
      ring
    · simp [Pi.add_apply, Pi.single_apply, h]
  simp only [hp, Finset.sum_add_distrib]
  simp
  ring

theorem exists_negative (a : Fin 5 → ℤ) (hsum : ∑ i, a i = 0) (ha : a ≠ 0) :
    ∃ j, a j < 0 := by
  by_contra hn
  have hnonneg (i : Fin 5) : 0 ≤ a i := le_of_not_gt (fun h => hn ⟨i, h⟩)
  apply ha
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) => hnonneg k)).mp hsum i
      (Finset.mem_univ i)

theorem sum_sq_eq_zero (a : Fin 5 → ℤ) (h : ∑ i, (a i) ^ 2 = 0) : a = 0 := by
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 5))) => sq_nonneg (a k))).mp h i
      (Finset.mem_univ i)
  change a i = 0
  nlinarith

theorem two_le_sum_sq (a : Fin 5 → ℤ) (hsum : ∑ i, a i = 0) (ha : a ≠ 0) :
    2 ≤ ∑ i, (a i) ^ 2 := by
  obtain ⟨j, hj⟩ := exists_negative a hsum ha
  have hb : (∑ i, (a + (Pi.single j 1 : Fin 5 → ℤ)) i) = 1 := by
    simp [Pi.add_apply, Finset.sum_add_distrib, hsum]
  have hm := sum_le_sum_sq (a + (Pi.single j 1 : Fin 5 → ℤ))
  rw [hb, sum_sq_add_single] at hm
  omega

theorem norm_two_coordinates (a : Fin 5 → ℤ) (hsum : ∑ i, a i = 0)
    (hsq : ∑ i, (a i) ^ 2 = 2) :
    ∃ i j : Fin 5, i ≠ j ∧ a = Pi.single i 1 - Pi.single j 1 := by
  have ha : a ≠ 0 := by
    intro h
    simp [h] at hsq
  obtain ⟨j, hj⟩ := exists_negative a hsum ha
  let b : Fin 5 → ℤ := a + Pi.single j 1
  have hb : (∑ i, b i) = 1 := by
    simp [b, Pi.add_apply, Finset.sum_add_distrib, hsum]
  have hbq : (∑ i, (b i) ^ 2) = 3 + 2 * a j := by
    dsimp only [b]
    rw [sum_sq_add_single, hsq]
    ring
  have hm := sum_le_sum_sq b
  have hjone : a j = -1 := by omega
  have hbqone : (∑ i, (b i) ^ 2) = 1 := by omega
  have hbinary : ∀ i, b i = 0 ∨ b i = 1 :=
    (sum_eq_sum_sq_iff b).mp (hb.trans hbqone.symm)
  have hex : ∃ i, b i = 1 := by
    by_contra hn
    have hz (i : Fin 5) : b i = 0 :=
      (hbinary i).resolve_right (fun h => hn ⟨i, h⟩)
    simp [hz] at hb
  obtain ⟨i, hi⟩ := hex
  have hle (k : Fin 5) (_ : k ∈ (Finset.univ : Finset (Fin 5))) :
      (Pi.single i 1 : Fin 5 → ℤ) k ≤ b k := by
    by_cases hk : k = i
    · subst k
      simp [hi]
    · have hk0 : 0 ≤ b k := by rcases hbinary k with h | h <;> simp [h]
      simpa [Pi.single_apply, hk] using hk0
  have heqsum : (∑ k, (Pi.single i 1 : Fin 5 → ℤ) k) = ∑ k, b k := by
    simp [hb]
  have heq : Pi.single i 1 = b := by
    funext k
    exact (Finset.sum_eq_sum_iff_of_le hle).mp heqsum k (Finset.mem_univ k)
  have hbj : b j = 0 := by simp [b, Pi.add_apply, hjone]
  refine ⟨i, j, ?_, ?_⟩
  · intro hij
    subst i
    omega
  · funext k
    have hk := congrFun heq k
    change (Pi.single i 1 : Fin 5 → ℤ) k = a k + (Pi.single j 1 : Fin 5 → ℤ) k at hk
    change a k = (Pi.single i 1 : Fin 5 → ℤ) k - (Pi.single j 1 : Fin 5 → ℤ) k
    omega

theorem coroot_sum_sq (i j : Fin 5) (hij : i ≠ j) :
    ∑ k, ((coroot (Fin 5) i j).val k) ^ 2 = 2 := by
  change (∑ k, ((Pi.single i 1 : Fin 5 → ℤ) k - (Pi.single j 1 : Fin 5 → ℤ) k) ^ 2) = 2
  simp [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Pi.single_apply, hij, Ne.symm hij]

theorem cocharacter_norm_two_iff (a : Cocharacter (Fin 5)) :
    (∑ i, (a.val i) ^ 2) = 2 ↔
      ∃ i j : Fin 5, i ≠ j ∧ a = coroot (Fin 5) i j := by
  constructor
  · intro h
    obtain ⟨i, j, hij, ha⟩ := norm_two_coordinates a.val a.property h
    exact ⟨i, j, hij, Subtype.ext ha⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact coroot_sum_sq i j hij

end Feit.TypeA4RootCoordinatesR20
