import Feit.FiniteJacobiTrudiR3

/-! Independence of the row bound in the actual finite Jacobi--Trudi
construction. This is the zero-padding convention in Macdonald I.3 (3.4),
p.41: every determinant size at least the length of the partition gives the
same polynomial. The variable alphabet is held fixed throughout. -/

noncomputable section
namespace Feit.FiniteSchurPaddingR3
open FiniteJacobiTrudiR3

theorem rowLen_eq_zero_of_length_le (μ : YoungDiagram) (r : ℕ)
    (hr : μ.colLen 0 ≤ r) : μ.rowLen r = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  have hcell : (r, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
  have hlt : r < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hcell
  omega

theorem rows_succ_eq_snoc (μ : YoungDiagram) (r : ℕ)
    (hr : μ.colLen 0 ≤ r) :
    (fun i : Fin (r + 1) => μ.rowLen i.val) =
      Fin.snoc (fun i : Fin r => μ.rowLen i.val) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.val_last, Fin.snoc_last] using rowLen_eq_zero_of_length_le μ r hr
  · simp only [Fin.val_castSucc, Fin.snoc_castSucc]

variable (σ : Type*) [Fintype σ] [DecidableEq σ] (R : Type*) [CommRing R]

/-- Every legal finite row bound gives the same literal Young-diagram Schur polynomial. -/
theorem jacobiTrudi_rows_eq_schur (μ : YoungDiagram) (r : ℕ)
    (hr : μ.colLen 0 ≤ r) :
    jacobiTrudi σ R (fun i : Fin r => μ.rowLen i.val) = schur σ R μ := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
      rw [rows_succ_eq_snoc μ r hr, jacobiTrudi_snoc_zero]
      exact ih

theorem jacobiTrudi_rows_eq (μ : YoungDiagram) (r s : ℕ)
    (hr : μ.colLen 0 ≤ r) (hs : μ.colLen 0 ≤ s) :
    jacobiTrudi σ R (fun i : Fin r => μ.rowLen i.val) =
      jacobiTrudi σ R (fun i : Fin s => μ.rowLen i.val) := by
  rw [jacobiTrudi_rows_eq_schur σ R μ r hr, jacobiTrudi_rows_eq_schur σ R μ s hs]

end Feit.FiniteSchurPaddingR3
