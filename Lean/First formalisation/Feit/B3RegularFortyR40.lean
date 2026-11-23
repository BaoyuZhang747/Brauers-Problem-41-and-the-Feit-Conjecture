import Feit.FiniteFieldMatrixCarrier
import Mathlib.FieldTheory.Finite.Trace

/-! The original regular-multiplication element of SL4(3) used for rows74/75.
The actual field extension and chosen basis are retained; no matrix-order
or norm-one generator is a hypothesis. -/

noncomputable section
open scoped BigOperators
namespace Feit.B3RegularFortyR40

variable {F K : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]

/-- The literal regular-multiplication matrix has order forty and its
twentieth power is the negative identity. -/
theorem exists_regular_forty
    (hF : Nat.card F = 3) (hK : Nat.card K = 81)
    (b : Module.Basis (Fin 4) F K) :
    ∃ d : Kˣ, orderOf d = 40 ∧ Algebra.norm F (d : K) = 1 ∧
      (d : K) ^ 20 = -1 ∧
      ∃ u : Matrix.SpecialLinearGroup (Fin 4) F,
        (u : Matrix (Fin 4) (Fin 4) F) = Algebra.leftMulMatrix b (d : K) ∧
        orderOf u = 40 ∧
        ((u ^ 20 : Matrix.SpecialLinearGroup (Fin 4) F) :
          Matrix (Fin 4) (Fin 4) F) = -1 := by
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order K
    (show 40 ∣ Nat.card K - 1 by rw [hK]; decide)
  have hd40 : d ^ 40 = 1 := by rw [← hd]; exact pow_orderOf_eq_one d
  have hd40K : (d : K) ^ 40 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun a : Kˣ => (a : K)) hd40
  have hd20 : (d : K) ^ 20 = -1 := by
    have hs : ((d : K) ^ 20) ^ 2 = 1 := by
      rw [← pow_mul]
      exact hd40K
    rcases sq_eq_one_iff.mp hs with he | he
    · have heU : d ^ 20 = 1 := Units.ext (by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using he)
      have hdiv := orderOf_dvd_of_pow_eq_one heU
      rw [hd] at hdiv
      exact False.elim ((show ¬ (40 : ℕ) ∣ 20 by decide) hdiv)
    · exact he
  have hdim : Module.finrank F K = 4 := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  have hnorm : Algebra.norm F (d : K) = 1 := by
    apply (algebraMap F K).injective
    rw [FiniteField.algebraMap_norm_eq_pow_sum, hdim, hF, map_one]
    have hsum : (∑ i ∈ Finset.range 4, (3 : ℕ) ^ i) = 40 := by decide
    rw [hsum]
    exact hd40K
  let u : Matrix.SpecialLinearGroup (Fin 4) F :=
    ⟨Algebra.leftMulMatrix b (d : K),
      (Algebra.norm_eq_matrix_det b (d : K)).symm.trans hnorm⟩
  have hm : orderOf (Algebra.leftMulMatrix b (d : K)) = orderOf d := by
    exact orderOf_injective
      ((Algebra.leftMulMatrix b).toMonoidHom.comp (Units.coeHom K))
      ((Algebra.leftMulMatrix_injective b).comp Units.val_injective) d
  have hu : orderOf u = 40 := by
    have he := orderOf_injective Matrix.SpecialLinearGroup.coeMonoidHom
      Matrix.SpecialLinearGroup.coeMonoidHom_injective u
    exact he.symm.trans (hm.trans hd)
  have hu20 : ((u ^ 20 : Matrix.SpecialLinearGroup (Fin 4) F) :
      Matrix (Fin 4) (Fin 4) F) = -1 := by
    change (Algebra.leftMulMatrix b (d : K)) ^ 20 = -1
    rw [← map_pow, hd20, map_neg, map_one]
  exact ⟨d, hd, hnorm, hd20, u, rfl, hu, hu20⟩

end Feit.B3RegularFortyR40
