import Feit.CenteredStringHermitianR2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Concrete coordinates and even dimension of the centered degree-one matrix grade.
The coordinate space is the actual set of matrix-unit positions of the given
weight difference. Reversal swaps positive and nonpositive row-weight halves
of degree one. The parity argument is over integer weights and is independent
of the characteristic of the coefficient field. -/

noncomputable section
namespace Feit.CenteredGradeDimensionR2
open MatrixWeightTracePairingR2

variable {n : Type*}

/-- The literal matrix-unit positions belonging to a weight grade. -/
abbrev Positions (w : n → ℤ) (d : ℤ) := {ij : n × n // w ij.1 - w ij.2 = d}

instance positionsFintype [Fintype n] (w : n → ℤ) (d : ℤ) : Fintype (Positions w d) :=
  inferInstanceAs (Fintype {ij : n × n // w ij.1 - w ij.2 = d})

variable (K : Type*) [Field K]

/-- Restriction to the allowed entries is an actual coordinate equivalence. -/
def coordinates (w : n → ℤ) (d : ℤ) : grade K w d ≃ₗ[K] (Positions w d → K) where
  toFun x ij := x.val ij.val.1 ij.val.2
  invFun f := ⟨fun i j => if h : w i - w j = d then f ⟨(i,j), h⟩ else 0, by
    intro i j hij
    simp only [dif_neg hij]⟩
  left_inv x := by
    apply Subtype.ext
    ext i j
    by_cases h : w i - w j = d
    · simp [h]
    · simp [h, x.property i j h]
  right_inv f := by
    ext ij
    simp only [dif_pos ij.property]

  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The dimension is counted by actual allowed matrix units. -/
theorem finrank_grade [Fintype n] (w : n → ℤ) (d : ℤ) :
    Module.finrank K (grade K w d) = Fintype.card (Positions w d) := by
  rw [(coordinates K w d).finrank_eq]
  simp

variable {K} (w : n → ℤ) (r : Equiv.Perm n)
  (hr : Function.Involutive r) (hw : ∀ i, w (r i) = -w i)

/-- Reversal and transposition together preserve the degree-one positions. -/
def reversePosition : Positions w 1 → Positions w 1 := fun ij =>
  ⟨(r ij.val.2, r ij.val.1), by
    rw [hw, hw]
    have h := ij.property
    omega⟩

include hr in
theorem reversePosition_involutive : Function.Involutive (reversePosition w r hw) := by
  intro ij
  apply Subtype.ext
  change (r (r ij.val.1), r (r ij.val.2)) = ij.val
  exact Prod.ext (hr ij.val.1) (hr ij.val.2)

/-- A fixed position would give an odd integer equal to twice a weight. -/
theorem reversePosition_ne_self (ij : Positions w 1) : reversePosition w r hw ij ≠ ij := by
  intro he
  have he₁ := congrArg (fun x : Positions w 1 => x.val.1) he
  change r ij.val.2 = ij.val.1 at he₁
  have hw₁ := hw ij.val.2
  rw [he₁] at hw₁
  have h := ij.property
  omega

/-- The two actual halves of the degree-one coordinate set are equinumerous. -/
def positiveNegativeEquiv :
    {ij : Positions w 1 // 0 < w ij.val.1} ≃
      {ij : Positions w 1 // ¬ 0 < w ij.val.1} where
  toFun ij := ⟨reversePosition w r hw ij.val, by
    change ¬ 0 < w (r ij.val.val.2)
    rw [hw]
    have h := ij.val.property
    have hp := ij.property
    omega⟩
  invFun ij := ⟨reversePosition w r hw ij.val, by
    change 0 < w (r ij.val.val.2)
    rw [hw]
    have h := ij.val.property
    have hp := ij.property
    omega⟩
  left_inv ij := Subtype.ext (reversePosition_involutive w r hr hw ij.val)
  right_inv ij := Subtype.ext (reversePosition_involutive w r hr hw ij.val)

include r hr hw in
/-- Evenness is proved by the actual reversal of matrix-unit positions. -/
theorem even_card_positions [Fintype n] : Even (Fintype.card (Positions w 1)) := by
  classical
  let P : Positions w 1 → Prop := fun ij => 0 < w ij.val.1
  have he : Fintype.card {ij // P ij} = Fintype.card {ij // ¬ P ij} :=
    Fintype.card_congr (positiveNegativeEquiv w r hr hw)
  rw [Fintype.card_subtype_compl] at he
  have hle := Fintype.card_subtype_le P
  refine ⟨Fintype.card {ij // P ij}, ?_⟩
  omega

include r hr hw in
/-- Generic centered-weight parity for an actual matrix grade. -/
theorem even_finrank_grade_one [Fintype n] : Even (Module.finrank K (grade K w 1)) := by
  rw [finrank_grade]
  exact even_card_positions w r hr hw

section Centered
variable (K) {S : Type*} [Fintype S] (lengths : S → ℕ)

/-- The actual centered Jordan-string grade has even dimension in all characteristics. -/
theorem centered_even_finrank :
    Even (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1)) :=
  even_finrank_grade_one (CenteredJordanSumR2.weights lengths)
    (CenteredStringHermitianR2.reversal lengths)
    (CenteredStringHermitianR2.reversal_involutive lengths)
    (CenteredStringHermitianR2.weights_reversal lengths)

end Centered
end Feit.CenteredGradeDimensionR2
