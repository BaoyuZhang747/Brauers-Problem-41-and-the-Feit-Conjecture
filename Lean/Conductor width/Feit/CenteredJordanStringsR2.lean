import Feit.JordanStringMatricesR2
import Feit.MatrixWeightTracePairingR2

/-! Homogeneous maps commuting with actual centered Jordan shifts.

The constraints on the degree are deduced from the entries of an actual
intertwiner. In particular a degree-one commuting map is zero, in every
characteristic. This proves the individual-string calculation in
`uniform_staircases.tex:94--103`; the assembly of multiple strings is separate.
-/

namespace Feit.CenteredJordanStringsR2

open JordanStringMatricesR2

/-- The centered string has weights `d-1,d-3,...,1-d`. -/
def weight (d : ℕ) (i : Fin d) : ℤ := (d : ℤ) - 1 - 2 * (i.val : ℤ)

theorem weight_rev (d : ℕ) (i : Fin d) : weight d i.rev = -weight d i := by
  dsimp [weight]
  omega

variable (K : Type*) [Field K]

/-- Literal homogeneous rectangular matrices from the length-`e` string
to the length-`d` string. -/
def rectangularGrade (d e : ℕ) (a : ℤ) :
    Submodule K (Matrix (Fin d) (Fin e) K) where
  carrier := {x | ∀ i j, weight d i - weight e j ≠ a → x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j hij
    simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  smul_mem' := by
    intro c x hx i j hij
    simp only [Matrix.smul_apply, hx i j hij, smul_zero]

theorem rectangularGrade_self (d : ℕ) (a : ℤ) :
    rectangularGrade K d d a = MatrixWeightTracePairingR2.grade K (weight d) a := rfl

/-- The actual shift lowers centered degree by two. -/
theorem shift_mem_grade (d : ℕ) :
    shift K d ∈ MatrixWeightTracePairingR2.grade K (weight d) (-2) := by
  intro i j hij
  have hshift : i.val ≠ j.val + 1 := by
    intro h
    apply hij
    dsimp [weight]
    omega
  simp [shift, translation, hshift]

variable {K}

/-- Every nonzero homogeneous intertwiner has precisely a source-allowed
degree, with the offset forced by the actual endpoints of the strings. -/
theorem exists_degree_offset {d e : ℕ} (a : ℤ)
    (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e)
    (hgrade : x ∈ rectangularGrade K d e a) (hne : x ≠ 0) :
    ∃ k : ℕ, max 0 ((d : ℤ) - (e : ℤ)) ≤ (k : ℤ) ∧
      a = (d : ℤ) - (e : ℤ) - 2 * (k : ℤ) := by
  have hex : ∃ i j, x i j ≠ 0 := by
    by_contra! h
    apply hne
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hex
  have hji := column_le_row_of_entry_ne_zero x hx i j hij
  have hlength := length_le_offset_of_entry_ne_zero x hx i j hij
  have hdegree : weight d i - weight e j = a := by
    by_contra h
    exact hij (hgrade i j h)
  refine ⟨i.val - j.val, ?_, ?_⟩
  · omega
  · dsimp [weight] at hdegree
    omega

/-- The upper bound on the degree is a conclusion of the actual commuting
equations, not a hypothesis about a Jordan decomposition. -/
theorem degree_le_neg_abs {d e : ℕ} (a : ℤ)
    (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e)
    (hgrade : x ∈ rectangularGrade K d e a) (hne : x ≠ 0) :
    a ≤ -|(d : ℤ) - (e : ℤ)| := by
  obtain ⟨k, hk, ha⟩ := exists_degree_offset a x hx hgrade hne
  by_cases hde : (d : ℤ) - (e : ℤ) < 0
  · rw [abs_of_neg hde]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

theorem positive_degree_intertwiner_eq_zero {d e : ℕ} (a : ℤ) (ha : 0 < a)
    (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e)
    (hgrade : x ∈ rectangularGrade K d e a) : x = 0 := by
  by_contra hne
  have hbound := degree_le_neg_abs a x hx hgrade hne
  have habs := abs_nonneg ((d : ℤ) - (e : ℤ))
  omega

/-- In particular, the actual degree-one commuting map in the manuscript
vanishes, including in characteristic two. -/
theorem degree_one_intertwiner_eq_zero {d e : ℕ}
    (x : Matrix (Fin d) (Fin e) K)
    (hx : shift K d * x = x * shift K e)
    (hgrade : x ∈ rectangularGrade K d e 1) : x = 0 :=
  positive_degree_intertwiner_eq_zero 1 (by decide) x hx hgrade

end Feit.CenteredJordanStringsR2
