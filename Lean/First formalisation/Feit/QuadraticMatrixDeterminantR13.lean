import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A quadratic matrix relation determines its determinant without a chosen
eigenbasis. Characteristic roots retain their multiplicities. The rational
conclusion is reflected from the actual coefficient embedding into Complex. -/
noncomputable section
namespace Feit.QuadraticMatrixDeterminantR13

private theorem prod_of_two_values {K : Type*} [CommRing K] (q : K)
    (s : Multiset K) (hs : ∀ x ∈ s, x = q ∨ x = -1) :
    ∃ a ≤ s.card, s.prod = (-1 : K) ^ (s.card - a) * q ^ a := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | cons x s ih =>
    obtain ⟨a, ha, hp⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    rcases hs x (Multiset.mem_cons_self x s) with rfl | rfl
    · refine ⟨a + 1, ?_, ?_⟩
      · simpa only [Multiset.card_cons] using Nat.succ_le_succ ha
      · rw [Multiset.prod_cons, hp, Multiset.card_cons, Nat.add_sub_add_right, pow_succ]
        ac_rfl
    · refine ⟨a, ha.trans (by simp), ?_⟩
      rw [Multiset.prod_cons, hp, Multiset.card_cons, Nat.add_one, Nat.succ_sub ha, pow_succ]
      ac_rfl

theorem root_eq_or_eq_neg_one {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (q : K)
    (hM : (M - q • 1) * (M + 1) = 0) {z : K} (hz : z ∈ M.charpoly.roots) :
    z = q ∨ z = -1 := by
  let p : Polynomial K := (Polynomial.X - Polynomial.C q) * (Polynomial.X + 1)
  let f : Module.End K (I → K) := Matrix.toLinAlgEquiv' M
  have hp : Polynomial.aeval M p = 0 := by
    simpa [p, Algebra.algebraMap_eq_smul_one] using hM
  have hf : Polynomial.aeval f p = 0 := by
    change Polynomial.aeval (Matrix.toLinAlgEquiv' M) p = 0
    rw [Polynomial.aeval_algHom_apply, hp, map_zero]
  have he : f.HasEigenvalue z := by
    apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
    change z ∈ spectrum K (Matrix.toLinAlgEquiv' M)
    rw [AlgEquiv.spectrum_eq]
    exact Matrix.mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots hz)
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have hv0 : p.eval z • v = 0 := by
    rw [← Module.End.aeval_apply_of_hasEigenvector hv, hf]
    rfl
  have hpz : p.eval z = 0 := (smul_eq_zero.mp hv0).resolve_right hv.2
  have hmul : (z - q) * (z + 1) = 0 := by simpa [p] using hpz
  rcases mul_eq_zero.mp hmul with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem det_eq_of_quadratic {K I : Type*} [Field K] [IsAlgClosed K]
    [Fintype I] [DecidableEq I] (M : Matrix I I K) (q : K)
    (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ a ≤ Fintype.card I, M.det = (-1 : K) ^ (Fintype.card I - a) * q ^ a := by
  obtain ⟨a, ha, hp⟩ := prod_of_two_values q M.charpoly.roots
    (fun z hz => root_eq_or_eq_neg_one M q hM hz)
  have hc : M.charpoly.roots.card = Fintype.card I := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]
  refine ⟨a, hc ▸ ha, ?_⟩
  rw [Matrix.det_eq_prod_roots_charpoly, hp, hc]

theorem rational_det_eq_of_quadratic {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℚ) (q : ℚ) (hM : (M - q • 1) * (M + 1) = 0) :
    ∃ a ≤ Fintype.card I, M.det = (-1 : ℚ) ^ (Fintype.card I - a) * q ^ a := by
  let φ : ℚ →+* ℂ := algebraMap ℚ ℂ
  let F : Matrix I I ℚ →+* Matrix I I ℂ := φ.mapMatrix
  have hs : F (q • 1) = (q : ℂ) • (1 : Matrix I I ℂ) := by
    change (q • (1 : Matrix I I ℚ)).map φ = (q : ℂ) • 1
    ext i j
    by_cases hij : i = j <;>
      simp [φ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hij]
  have hC : (F M - (q : ℂ) • 1) * (F M + 1) = 0 := by
    simpa only [map_mul, map_sub, map_add, map_one, map_zero, hs] using congrArg F hM
  obtain ⟨a, ha, hd⟩ := det_eq_of_quadratic (F M) (q : ℂ) hC
  refine ⟨a, ha, ?_⟩
  apply Rat.cast_injective (α := ℂ)
  change φ M.det = φ ((-1 : ℚ) ^ (Fintype.card I - a) * q ^ a)
  have hq : φ q = (q : ℂ) := rfl
  simpa only [map_mul, map_pow, map_neg, map_one, hq] using (φ.map_det M).trans hd

end Feit.QuadraticMatrixDeterminantR13
