import Feit.SpecialLinearCorrectedGraphR6

/-! Equal-dimensional paired blocks carry opposite integer weights, and fixed
blocks carry weight zero. The literal block exchange followed by graph
inversion fixes the resulting original SL cocharacter. This constructs the
matrix model in typea_proper_levi.tex 63--71; identification with the original
semisimple scalar-label orbit spaces remains a separate obligation. -/

noncomputable section
open scoped BigOperators
namespace Feit.PairedWeightGraphCocharacterR6
open Matrix GeneralLinearCocharacterPointsR6 GeneralLinearWeightCentralizerR6

variable (J Z : Type*) [Fintype J] [DecidableEq J] [Fintype Z] [DecidableEq Z]
  (d : J → ℕ) (a : J → ℤ)

abbrev Index := ((Σj:J,Fin (d j)) × Bool) ⊕ Z

def weights : Index J Z d → ℤ
  | Sum.inl (j,b) => if b then a j.1 else -a j.1
  | Sum.inr _ => 0

def exchange : Equiv.Perm (Index J Z d) where
  toFun
    | Sum.inl (j,b) => Sum.inl (j,!b)
    | Sum.inr z => Sum.inr z
  invFun
    | Sum.inl (j,b) => Sum.inl (j,!b)
    | Sum.inr z => Sum.inr z
  left_inv i := by rcases i with ⟨j,b⟩ | z; cases b <;> rfl; rfl
  right_inv i := by rcases i with ⟨j,b⟩ | z; cases b <;> rfl; rfl

theorem reverse_weights (i : Index J Z d) :
    weights J Z d a (exchange J Z d i) = -weights J Z d a i := by
  rcases i with ⟨j,b⟩ | z
  · cases b <;> simp [exchange,weights]
  · simp [exchange,weights]

theorem weights_sum : ∑i,weights J Z d a i=0 :=
  GeneralLinearCorrectedGraphR6.weights_sum (Index J Z d) (weights J Z d a)
    (exchange J Z d) (reverse_weights J Z d a)

theorem weights_distinct (j : J) (i : Fin (d j)) (ha : a j≠0) :
    weights J Z d a (Sum.inl (⟨j,i⟩,true)) ≠
      weights J Z d a (Sum.inl (⟨j,i⟩,false)) := by
  simp only [weights,Bool.false_eq_true,if_false,if_true]
  omega

variable (A : Type*) [CommRing A]

def coordinates : SpecialLinearGroup (Index J Z d) (LaurentPolynomial A) :=
  SpecialLinearLaurentCentralizerR6.coordinates (Index J Z d) (weights J Z d a) A
    (weights_sum J Z d a)

theorem coordinates_matrix : (coordinates J Z d a A).val=
    Matrix.diagonal (fun i => LaurentPolynomial.T (weights J Z d a i)) := rfl

theorem graph_fixes_coordinates :
    SpecialLinearCorrectedGraphR6.corrected (Index J Z d) (LaurentPolynomial A)
      (exchange J Z d) (coordinates J Z d a A)=coordinates J Z d a A :=
  SpecialLinearCorrectedGraphR6.corrected_coordinates (Index J Z d) A
    (weights J Z d a) (exchange J Z d) (reverse_weights J Z d a) _

theorem graph_preserves_GL (g : GeneralLinearGroup (Index J Z d) A) :
    GeneralLinearCorrectedGraphR6.corrected (Index J Z d) A (exchange J Z d) g∈
      centralizer (Index J Z d) (weights J Z d a) A ↔
        g∈centralizer (Index J Z d) (weights J Z d a) A :=
  GeneralLinearCorrectedGraphR6.corrected_mem (Index J Z d) A
    (weights J Z d a) (exchange J Z d) (reverse_weights J Z d a) g

theorem graph_preserves_SL (g : SpecialLinearGroup (Index J Z d) A) :
    SpecialLinearCorrectedGraphR6.corrected (Index J Z d) A (exchange J Z d) g∈
      SpecialLinearWeightBlocksR6.specialCentralizer (Index J Z d) (weights J Z d a) A ↔
        g∈SpecialLinearWeightBlocksR6.specialCentralizer (Index J Z d) (weights J Z d a) A :=
  SpecialLinearCorrectedGraphR6.corrected_mem (Index J Z d) A
    (weights J Z d a) (exchange J Z d) (reverse_weights J Z d a) g

/-- The extra correction is an actual element of the proved centralizer. -/
theorem inner_corrected_point
    (c : centralizer (Index J Z d) (weights J Z d a) A) (t : Aˣ) :
    c.val * GeneralLinearCorrectedGraphR6.corrected (Index J Z d) A (exchange J Z d)
      (pointCocharacter (Index J Z d) (weights J Z d a) A t) * c.val⁻¹=
        pointCocharacter (Index J Z d) (weights J Z d a) A t := by
  rw [GeneralLinearCorrectedGraphR6.corrected_point (Index J Z d) A
    (weights J Z d a) (exchange J Z d) (reverse_weights J Z d a),
    commutes_of_mem, mul_assoc, mul_inv_cancel, mul_one]

end Feit.PairedWeightGraphCocharacterR6
