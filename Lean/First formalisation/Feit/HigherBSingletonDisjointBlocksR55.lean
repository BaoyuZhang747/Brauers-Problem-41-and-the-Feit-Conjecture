import Feit.HigherBSingletonShortRootR54
import Feit.DependentBlockDiagonalDetR6
import Feit.StandardMatrixFixedDeterminantR6

/-! The original disjoint-support matrices in the singleton higher-B proof.
The first three hyperbolic pairs carry g and its inverse transpose; the
fourth pair and central coordinate carry the literal short-root range.
All remaining hyperbolic pairs are fixed. The actual block map, injection,
determinant, quadratic-form preservation and field covariance are derived.
Identification with the original finite orthogonal/automorphism group and
its spinor map remains INTERNAL; no general orthogonal theory is rebuilt. -/
noncomputable section
open scoped Classical MatrixGroups BigOperators
set_option Elab.async false
namespace Feit.HigherBSingletonDisjointBlocksR55
open Matrix HigherBSingletonShortRootR54 MatrixGraphFrobeniusR3

abbrev blockSize (r : ℕ) (b : Fin 5) : ℕ :=
  match b.val with
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | _ => r
abbrev Index (r : ℕ) := Σ b : Fin 5, Fin (blockSize r b)

variable (k : Type) [Field k]

abbrev Factors := GL (Fin 3) k × (shortHom (F := k)).range

private def blockValues (r : ℕ) (z : Factors k) :
    ∀ b : Fin 5, GL (Fin (blockSize r b)) k :=
  Fin.cases z.1 (Fin.cases (inverseTranspose z.1)
    (Fin.cases (SpecialLinearGroup.toGL z.2.val)
      (Fin.cases 1 (Fin.cases 1 (fun i => Fin.elim0 i)))))

private def blockFactors (r : ℕ) : Factors k →*
    (∀ b : Fin 5, GL (Fin (blockSize r b)) k) where
  toFun := blockValues k r
  map_one' := by
    funext b
    fin_cases b
    · rfl
    · exact map_one inverseTranspose
    · exact map_one SpecialLinearGroup.toGL
    · rfl
    · rfl
  map_mul' z w := by
    funext b
    fin_cases b
    · rfl
    · exact map_mul inverseTranspose z.1 w.1
    · exact map_mul SpecialLinearGroup.toGL z.2.val w.2.val
    · change (1 : GL (Fin r) k) = 1 * 1
      simp
    · change (1 : GL (Fin r) k) = 1 * 1
      simp

/-- The active rank-nine block with the literal identity complement. -/
def matrixEmbedding (r : ℕ) : Factors k →* GL (Index r) k :=
  (DependentBlockDiagonalDetR6.blockHom (fun b => Fin (blockSize r b)) k).comp
    (blockFactors k r)

theorem matrixEmbedding_injective (r : ℕ) :
    Function.Injective (matrixEmbedding k r) := by
  intro z w h
  have hb := DependentBlockDiagonalDetR6.blockHom_injective
    (fun b => Fin (blockSize r b)) k h
  apply Prod.ext
  · exact congrFun hb (0 : Fin 5)
  · apply Subtype.ext
    apply Subtype.ext
    exact congrArg Units.val (congrFun hb (2 : Fin 5))

private theorem short_det (u : (shortHom (F := k)).range) :
    GeneralLinearGroup.det (SpecialLinearGroup.toGL u.val) = 1 := by
  apply Units.ext
  exact u.val.property

theorem matrixEmbedding_det (r : ℕ) (z : Factors k) :
    GeneralLinearGroup.det (matrixEmbedding k r z) = 1 := by
  change GeneralLinearGroup.det
    (DependentBlockDiagonalDetR6.blockHom (fun b => Fin (blockSize r b)) k
      (blockValues k r z)) = 1
  rw [DependentBlockDiagonalDetR6.blockHom_det]
  simp [Fin.prod_univ_succ, blockValues,
    StandardMatrixFixedDeterminantR6.inverseTranspose_det, short_det]

/-- A genuine special-linear embedding; its orthogonal equation is proved below. -/
def specialEmbedding (r : ℕ) : Factors k →* Matrix.SpecialLinearGroup (Index r) k where
  toFun z := ⟨(matrixEmbedding k r z).val,
    congrArg Units.val (matrixEmbedding_det k r z)⟩
  map_one' := by apply Subtype.ext; exact congrArg Units.val (map_one (matrixEmbedding k r))
  map_mul' z w := by
    apply Subtype.ext
    exact congrArg Units.val (map_mul (matrixEmbedding k r) z w)

theorem specialEmbedding_injective (r : ℕ) :
    Function.Injective (specialEmbedding k r) := by
  intro z w h
  apply matrixEmbedding_injective k r
  apply Units.ext
  exact congrArg Subtype.val h

/-- The split form on exactly r+4 hyperbolic pairs and one central coordinate. -/
def quadratic (r : ℕ) (v : Index r → k) : k :=
  dotProduct (fun i : Fin 3 => v ⟨0, i⟩) (fun i : Fin 3 => v ⟨1, i⟩) +
    HigherBSingletonShortRootR54.quadratic (fun i : Fin 3 => v ⟨2, i⟩) +
    dotProduct (fun i : Fin r => v ⟨3, i⟩) (fun i : Fin r => v ⟨4, i⟩)

private theorem block_apply (r : ℕ) (z : Factors k) (v : Index r → k)
    (b : Fin 5) (i : Fin (blockSize r b)) :
    ((matrixEmbedding k r z).val *ᵥ v) ⟨b, i⟩ =
      ((blockValues k r z b).val *ᵥ (fun j => v ⟨b, j⟩)) i := by
  change (Matrix.blockDiagonal' (fun b => (blockValues k r z b).val) *ᵥ v) ⟨b, i⟩ = _
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Fintype.sum_eq_single b]
  · simp
  · intro c hc
    exact Finset.sum_eq_zero fun _ _ => by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hc.symm, zero_mul]

private theorem hyperbolic_preserves (g : GL (Fin 3) k) (x y : Fin 3 → k) :
    dotProduct (g.val *ᵥ x) ((inverseTranspose g).val *ᵥ y) = dotProduct x y := by
  change dotProduct (g.val *ᵥ x) (g.inv.transpose *ᵥ y) = _
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    g.inv_val, Matrix.one_mulVec, dotProduct_comm]

theorem matrixEmbedding_preserves (r : ℕ) (z : Factors k) (v : Index r → k) :
    quadratic k r ((matrixEmbedding k r z).val *ᵥ v) = quadratic k r v := by
  have h0 : (fun i : Fin 3 => ((matrixEmbedding k r z).val *ᵥ v) ⟨0, i⟩) =
      z.1.val *ᵥ (fun j : Fin 3 => v ⟨0, j⟩) := by
    funext i
    exact block_apply k r z v 0 i
  have h1 : (fun i : Fin 3 => ((matrixEmbedding k r z).val *ᵥ v) ⟨1, i⟩) =
      (inverseTranspose z.1).val *ᵥ (fun j : Fin 3 => v ⟨1, j⟩) := by
    funext i
    exact block_apply k r z v 1 i
  have h2 : (fun i : Fin 3 => ((matrixEmbedding k r z).val *ᵥ v) ⟨2, i⟩) =
      (z.2.val : Matrix (Fin 3) (Fin 3) k) *ᵥ (fun j : Fin 3 => v ⟨2, j⟩) := by
    funext i
    exact block_apply k r z v 2 i
  have h3 : (fun i : Fin r => ((matrixEmbedding k r z).val *ᵥ v) ⟨3, i⟩) =
      (1 : Matrix (Fin r) (Fin r) k) *ᵥ (fun j : Fin r => v ⟨3, j⟩) := by
    funext i
    exact block_apply k r z v 3 i
  have h4 : (fun i : Fin r => ((matrixEmbedding k r z).val *ᵥ v) ⟨4, i⟩) =
      (1 : Matrix (Fin r) (Fin r) k) *ᵥ (fun j : Fin r => v ⟨4, j⟩) := by
    funext i
    exact block_apply k r z v 4 i
  unfold quadratic
  rw [h0, h1, h2, h3, h4]
  change dotProduct (z.1.val *ᵥ _) ((inverseTranspose z.1).val *ᵥ _) +
      HigherBSingletonShortRootR54.quadratic
        ((z.2.val : Matrix (Fin 3) (Fin 3) k) *ᵥ _) +
      dotProduct ((1 : Matrix (Fin r) (Fin r) k) *ᵥ _) (1 *ᵥ _) = _
  rw [hyperbolic_preserves, Matrix.one_mulVec, Matrix.one_mulVec]
  obtain ⟨t, ht⟩ := z.2.property
  rw [← ht]
  rw [show (shortHom t : Matrix (Fin 3) (Fin 3) k) = shortMatrix t.toAdd from rfl,
    short_preserves]

/-- Coefficient transport of the SAME one-parameter short-root matrix. -/
theorem short_map (sigma : k ≃+* k) (t : Multiplicative k) :
    SpecialLinearGroup.map sigma.toRingHom (shortHom t) =
      shortHom (Multiplicative.ofAdd (sigma t.toAdd)) := by
  apply Subtype.ext
  change (shortMatrix t.toAdd).map sigma = shortMatrix (sigma t.toAdd)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shortMatrix, map_ofNat]

def shortRangeMap (sigma : k ≃+* k) :
    (shortHom (F := k)).range →* (shortHom (F := k)).range where
  toFun u := ⟨SpecialLinearGroup.map sigma.toRingHom u.val, by
    obtain ⟨t, ht⟩ := u.property
    refine ⟨Multiplicative.ofAdd (sigma t.toAdd), ?_⟩
    rw [← ht, short_map]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' u v := by apply Subtype.ext; exact map_mul _ _ _

theorem matrixEmbedding_map (r : ℕ) (sigma : k ≃+* k) (z : Factors k) :
    coefficients sigma (matrixEmbedding k r z) =
      matrixEmbedding k r (coefficients sigma z.1, shortRangeMap k sigma z.2) := by
  apply Units.ext
  change (Matrix.blockDiagonal' (fun b => (blockValues k r z b).val)).map sigma =
    Matrix.blockDiagonal' (fun b =>
      (blockValues k r (coefficients sigma z.1, shortRangeMap k sigma z.2) b).val)
  rw [Matrix.blockDiagonal'_map _ _ (map_zero _)]
  congr 1
  funext b
  fin_cases b
  · rfl
  · rfl
  · rfl
  · change (1 : Matrix (Fin r) (Fin r) k).map sigma = 1
    simp
  · change (1 : Matrix (Fin r) (Fin r) k).map sigma = 1
    simp

theorem specialEmbedding_map (r : ℕ) (sigma : k ≃+* k) (z : Factors k) :
    SpecialLinearGroup.map sigma.toRingHom (specialEmbedding k r z) =
      specialEmbedding k r (coefficients sigma z.1, shortRangeMap k sigma z.2) := by
  apply Subtype.ext
  exact congrArg Units.val (matrixEmbedding_map k r sigma z)

end Feit.HigherBSingletonDisjointBlocksR55
