import Feit.SourceFixedDiagonalExponentR7

/-! Every point of the actual diagonal torus has literal unit coordinates.
For the constructed primal torus pair these coordinates have total product
one and satisfy the actual signed forward Frobenius equation. No chosen
coordinate equality or toral-character formula is assumed. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ClassicalDiagonalTorusCoordinatesR7
open Matrix ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDiagonalTorusR7
open GeneralLinearWeightCentralizerR6 ProjectiveDiagonalCentralizerR6

variable (L : Type) [Field L]

theorem exists_diagonal (n : ℕ) (g : GeneralLinearGroup (Fin n) L)
    (hg : g ∈ diagonalTorus L n) :
    ∃ u : Fin n → Lˣ, g = diagonalUnit L (Fin n) u := by
  have hz : ∀ i j : Fin n, i ≠ j → g.val i j = 0 := by
    intro i j hij
    apply (mem_centralizer (Fin n) (fun i => (i.val : ℤ)) L g).mp hg i j
    intro he
    apply hij
    apply Fin.ext
    exact_mod_cast he
  have hm : g.val = Matrix.diagonal (fun i => g.val i i) := by
    ext i j
    by_cases he : i = j
    · subst j; simp
    · simp [Matrix.diagonal_apply, he, hz i j he]
  have hd : ∀ i, g.val i i ≠ 0 := by
    have hn := GeneralLinearGroup.det_ne_zero g
    rw [hm, Matrix.det_diagonal] at hn
    intro i
    exact (Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i)
  refine ⟨fun i => Units.mk0 (g.val i i) (hd i), ?_⟩
  apply Units.ext
  exact hm

variable (F : Type) [Field F] [Finite F]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]

theorem exists_primal_coordinates (D : BlockDatum F L) (lower : Bool)
    (t : torusPoints F L D lower (diagonalPair F L D lower)) :
    ∃ u : Fin D.n → Lˣ,
      t.val.val = diagonalUnit L (Fin D.n) u ∧ (∏ i, u i) = 1 ∧
      (∀ i, u (D.permutation i) =
        u i ^ (if D.graph then -(Nat.card F : ℤ) else (Nat.card F : ℤ))) := by
  have ht : t.val.val ∈ torusConjugate L D.n 1 := t.property
  obtain ⟨g, hg, hgt⟩ := ht
  have hgval : g = t.val.val := by
    change (1 : GeneralLinearGroup (Fin D.n) L) * g * 1⁻¹ = t.val.val at hgt
    simpa only [one_mul, inv_one, mul_one] using hgt
  obtain ⟨u, hu⟩ := exists_diagonal L D.n g hg
  have htu : t.val.val = diagonalUnit L (Fin D.n) u := hgval.symm.trans hu
  have hp : t.val.val ∈ primal F L D.toFrobeniusDatum := by
    have hx := t.val.property
    cases lower
    · exact hx
    · exact hx.1
  have hdet : GeneralLinearGroup.det (diagonalUnit L (Fin D.n) u) = 1 := by
    rw [← htu]
    exact hp.1
  have hprod : (∏ i, u i) = 1 := by
    apply Units.ext
    have he := congrArg (fun x : Lˣ => (x : L)) hdet
    change (Matrix.diagonal (fun i => (u i : L))).det = 1 at he
    rw [Matrix.det_diagonal] at he
    simpa only [Units.coe_prod, Units.val_one] using he
  have hf : matrixFrobenius F L D.n D.permutation D.graph
      (diagonalUnit L (Fin D.n) u) = diagonalUnit L (Fin D.n) u := by
    rw [← htu]
    exact hp.2
  refine ⟨u, htu, hprod, ?_⟩
  intro i
  cases hb : D.graph
  · have hh := SourceFixedDiagonalExponentR7.linear_fixed_power F L D.n
      D.permutation.symm u (by simpa only [Equiv.symm_symm, hb] using hf)
        (D.permutation i)
    simpa only [hb, Bool.false_eq_true, ite_false, Equiv.symm_apply_apply] using hh.symm
  · have hh := SourceFixedDiagonalExponentR7.unitary_fixed_power F L D.n
      D.permutation.symm u (by simpa only [Equiv.symm_symm, hb] using hf)
        (D.permutation i)
    simpa only [hb, ite_true, Equiv.symm_apply_apply] using hh.symm

end Feit.ClassicalDiagonalTorusCoordinatesR7
