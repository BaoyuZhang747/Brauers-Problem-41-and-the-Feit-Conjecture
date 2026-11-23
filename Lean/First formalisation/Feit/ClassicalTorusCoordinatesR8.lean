import Feit.ClassicalDiagonalTorusCoordinatesR7

/-! Literal coordinates of every rational point of an arbitrary actual
TorusPair. Determinant one and the signed cycle equation are derived from
the represented point and the pair's genuine Frobenius equation. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalTorusCoordinatesR8
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDiagonalTorusR7
open ProjectiveDiagonalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_primal_coordinates (D : BlockDatum F L) (lower : Bool)
    (T : TorusPair F L D lower) (t : torusPoints F L D lower T) :
    ∃ u : Fin D.n → Lˣ,
      t.val.val = T.primalConjugator * diagonalUnit L (Fin D.n) u * T.primalConjugator⁻¹ ∧
      (∏ i, u i) = 1 ∧
      (∀ i, u (T.permutation i) =
        u i ^ (if D.graph then -(Nat.card F : ℤ) else (Nat.card F : ℤ))) := by
  obtain ⟨g, hg, hgt⟩ := t.property
  obtain ⟨u, hu⟩ := ClassicalDiagonalTorusCoordinatesR7.exists_diagonal L D.n g hg
  have htu : t.val.val = T.primalConjugator * diagonalUnit L (Fin D.n) u *
      T.primalConjugator⁻¹ := by
    change T.primalConjugator * g * T.primalConjugator⁻¹ = t.val.val at hgt
    rw [hu] at hgt
    exact hgt.symm
  have hp : t.val.val ∈ primal F L D.toFrobeniusDatum := by
    have hx := t.val.property
    cases lower
    · exact hx
    · exact hx.1
  have hdet : GeneralLinearGroup.det (diagonalUnit L (Fin D.n) u) = 1 := by
    have hd : GeneralLinearGroup.det t.val.val =
        GeneralLinearGroup.det (diagonalUnit L (Fin D.n) u) := by
      rw [htu, map_mul, map_mul, map_inv]
      rw [mul_right_comm, mul_inv_cancel, one_mul]
    exact hd.symm.trans hp.1
  have hprod : (∏ i, u i) = 1 := by
    apply Units.ext
    have he := congrArg (fun x : Lˣ => (x : L)) hdet
    change (Matrix.diagonal (fun i => (u i : L))).det = 1 at he
    rw [Matrix.det_diagonal] at he
    simpa only [Units.coe_prod, Units.val_one] using he
  have hconj := T.primal_equation u
  have hfix : matrixFrobenius F L D.n D.permutation D.graph t.val.val = t.val.val := hp.2
  rw [← htu, hfix] at hconj
  have hd : diagonalUnit L (Fin D.n) (diagonalFrobenius F L D.n T.permutation D.graph u) =
      diagonalUnit L (Fin D.n) u := by
    apply (MulAut.conj T.primalConjugator).injective
    exact hconj.symm.trans htu
  have hf : matrixFrobenius F L D.n T.permutation D.graph
      (diagonalUnit L (Fin D.n) u) = diagonalUnit L (Fin D.n) u := by
    rw [matrixFrobenius_diagonal]
    exact hd
  refine ⟨u, htu, hprod, ?_⟩
  intro i
  cases hb : D.graph
  · have hh := SourceFixedDiagonalExponentR7.linear_fixed_power F L D.n
      T.permutation.symm u (by simpa only [Equiv.symm_symm, hb] using hf) (T.permutation i)
    simpa only [hb, Bool.false_eq_true, ite_false, Equiv.symm_apply_apply] using hh.symm
  · have hh := SourceFixedDiagonalExponentR7.unitary_fixed_power F L D.n
      T.permutation.symm u (by simpa only [Equiv.symm_symm, hb] using hf) (T.permutation i)
    simpa only [hb, ite_true, Equiv.symm_apply_apply] using hh.symm

end Feit.ClassicalTorusCoordinatesR8
