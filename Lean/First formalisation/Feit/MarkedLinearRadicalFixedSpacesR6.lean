import Feit.MarkedLinearParabolicProjectionR6

/-! Recover the marked linear flag from the actual unipotent radical.
The first flag step is its fixed space.  When the middle is nonempty,
the second is the inverse image of the fixed space on the first quotient.
All transvections used have coefficient one, so characteristic two is included. -/

noncomputable section
namespace Feit.MarkedLinearRadicalFixedSpacesR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6
open MarkedLinearParabolicProjectionR6

variable (K : Type*) [Field K] (l v : ℕ)

theorem radical_entry (g : ambient K l v) (hg : g ∈ unipotentRadical K l v)
    (i j : Index l v) (hij : block l v j ≤ block l v i) :
    g.val i j = (1 : Matrix (Index l v) (Index l v) K) i j := by
  obtain ⟨hp, hu⟩ := (mem_unipotentRadical_iff K l v g).mp hg
  by_cases he : block l v i = block l v j
  · have h := congr_fun₂ hu i j
    simpa [diagonalPart, he] using h
  · have hlt : block l v j < block l v i := lt_of_le_of_ne hij (Ne.symm he)
    have hne : i ≠ j := fun h => he (congrArg (block l v) h)
    rw [hp hlt]
    simp [Matrix.one_apply, hne]

def upperTransvection (i j : Index l v) (hij : block l v i < block l v j) (c : K) :
    ambient K l v :=
  Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection
    (show i ≠ j from fun h => (ne_of_lt hij) (congrArg (block l v) h)) c)

theorem upperTransvection_mem (i j : Index l v) (hij : block l v i < block l v j) (c : K) :
    upperTransvection K l v i j hij c ∈ unipotentRadical K l v := by
  apply (mem_unipotentRadical_iff K l v _).mpr
  constructor
  · exact Matrix.blockTriangular_transvection (le_of_lt hij) c
  · ext m n
    change (if block l v m = block l v n then (Matrix.transvection i j c) m n else 0) =
      (1 : Matrix (Index l v) (Index l v) K) m n
    by_cases hmn : block l v m = block l v n
    · have hzero : (Matrix.single i j c) m n = 0 := by
        by_cases hmi : m = i
        · subst m
          have hnj : n ≠ j := fun h => (ne_of_lt hij) (hmn.trans (congrArg (block l v) h))
          simp [Matrix.single, hnj.symm]
        · simp [Matrix.single, Ne.symm hmi]
      simp [hmn, Matrix.transvection, hzero]
    · have hne : m ≠ n := fun h => hmn (congrArg (block l v) h)
      simp [hmn, Matrix.one_apply, hne]

theorem upperTransvection_mulVec_at (i j : Index l v)
    (hij : block l v i < block l v j) (c : K) (x : Index l v → K) :
    ((upperTransvection K l v i j hij c).val *ᵥ x) i = x i + c * x j := by
  change ((Matrix.transvection i j c) *ᵥ x) i = _
  simp [Matrix.transvection, Matrix.add_mulVec, Matrix.single_mulVec]

theorem radical_fixes_first (g : ambient K l v) (hg : g ∈ unipotentRadical K l v)
    (x : Index l v → K) (hx : x ∈ firstSpace K l v) : g.val *ᵥ x = x := by
  ext i
  calc
    (g.val *ᵥ x) i = ((1 : Matrix (Index l v) (Index l v) K) *ᵥ x) i := by
      change (∑ j, g.val i j * x j) = ∑ j, (1 : Matrix (Index l v) (Index l v) K) i j * x j
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj0 : block l v j = 0
      · rw [radical_entry K l v g hg i j (by omega)]
      · have hz := hx j (Nat.pos_of_ne_zero hj0)
        simp [hz]
    _ = x i := congrFun (Matrix.one_mulVec x) i

theorem fixed_iff_first (hl : 0 < l) (x : Index l v → K) :
    (∀ g : ambient K l v, g ∈ unipotentRadical K l v → g.val *ᵥ x = x) ↔
      x ∈ firstSpace K l v := by
  constructor
  · intro hx j hj
    let i : Index l v := Sum.inl ⟨0, hl⟩
    have hij : block l v i < block l v j := hj
    have he := congrFun (hx (upperTransvection K l v i j hij 1)
      (upperTransvection_mem K l v i j hij 1)) i
    rw [upperTransvection_mulVec_at, one_mul] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  · exact fun hx g hg => radical_fixes_first K l v g hg x hx

theorem radical_middle_displacement (g : ambient K l v) (hg : g ∈ unipotentRadical K l v)
    (x : Index l v → K) (hx : x ∈ firstMiddleSpace K l v) :
    g.val *ᵥ x - x ∈ firstSpace K l v := by
  intro i hi
  change (g.val *ᵥ x) i - x i = 0
  apply sub_eq_zero.mpr
  calc
    (g.val *ᵥ x) i = ((1 : Matrix (Index l v) (Index l v) K) *ᵥ x) i := by
      change (∑ j, g.val i j * x j) = ∑ j, (1 : Matrix (Index l v) (Index l v) K) i j * x j
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hj1 : block l v j ≤ 1
      · rw [radical_entry K l v g hg i j (by omega)]
      · have hz := hx j (lt_of_not_ge hj1)
        simp [hz]
    _ = x i := congrFun (Matrix.one_mulVec x) i

theorem quotient_fixed_iff_middle (hv : 0 < v) (x : Index l v → K) :
    (∀ g : ambient K l v, g ∈ unipotentRadical K l v →
      g.val *ᵥ x - x ∈ firstSpace K l v) ↔ x ∈ firstMiddleSpace K l v := by
  constructor
  · intro hx j hj
    let i : Index l v := Sum.inr (Sum.inl ⟨0, hv⟩)
    have hij : block l v i < block l v j := hj
    have he := hx (upperTransvection K l v i j hij 1)
      (upperTransvection_mem K l v i j hij 1) i (by simp [i])
    change ((upperTransvection K l v i j hij 1).val *ᵥ x) i - x i = 0 at he
    rw [upperTransvection_mulVec_at, one_mul, add_sub_cancel_left] at he
    exact he
  · exact fun hx g hg => radical_middle_displacement K l v g hg x hx

end Feit.MarkedLinearRadicalFixedSpacesR6
