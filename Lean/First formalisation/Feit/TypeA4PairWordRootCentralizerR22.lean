import Feit.TypeA4PairMatrixPointCentralizerR22
import Feit.TypeA4PairWordTorusConjugationR21
import Feit.TypeA4PairRootGeneratedFrobeniusR21

/-! Literal word conjugates of the existing simple-root parameters stay in
the SAME root-generated matrix group. Their torus weight is derived from
the actual word action. Nonzero parameters centralize the original order-five
point exactly when that original root label belongs to either A4 root set.
The word and simple label remain explicit; no independence or full
centralizer-generation assertion is made. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairWordRootCentralizerR22
open TypeADiagonalLatticesR8 TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open TypeA4PairQuarterTurnReflectionWordR20 TypeA4PairQuarterTurnUnitR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootParametersR21
open TypeA4PairTorusMatricesR21 TypeA4PairTorusRootConjugationR21
open TypeA4PairWordTorusConjugationR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairOrderFivePointR20
open TypeA4PairOrderFiveMatrixPointR21 TypeA4PairMatrixPointCentralizerR22
open TypeA4PairKernelRootsR20

attribute [local instance] rootFintype

theorem wordAction_isometry (w : List (Fin 8)) (x y : glued) :
    pairForm (wordAction w x).val (wordAction w y).val = pairForm x.val y.val := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
      simp only [wordAction_cons, LinearEquiv.mul_apply]
      exact (ih _ _).trans (simpleReflection_isometry i x y)

variable (k : Type*) [Field k]

def wordRootHom (w : List (Fin 8)) (i : Fin 8) :
    Multiplicative k →* (Matrix Index Index k)ˣ :=
  (MulAut.conj (wordUnit k w)).toMonoidHom.comp (rootHom k i)

theorem wordRootHom_apply (w : List (Fin 8)) (i : Fin 8) (a : Multiplicative k) :
    wordRootHom k w i a = wordUnit k w * rootHom k i a * (wordUnit k w)⁻¹ := rfl

theorem wordRootHom_injective (w : List (Fin 8)) (i : Fin 8) :
    Function.Injective (wordRootHom k w i) :=
  (MulAut.conj (wordUnit k w)).injective.comp (rootHom_injective k i)

theorem wordRootHom_mem (w : List (Fin 8)) (i : Fin 8) (a : k) :
    wordRootHom k w i (Multiplicative.ofAdd a) ∈ rootGenerated k := by
  rw [wordRootHom_apply]
  exact (rootGenerated k).mul_mem
    ((rootGenerated k).mul_mem (wordUnit_mem k w) (rootHom_mem k i a))
    ((rootGenerated k).inv_mem (wordUnit_mem k w))

theorem torus_wordRootHom_conjugation (w : List (Fin 8))
    (t : glued →+ Additive kˣ) (i : Fin 8) (a : k) :
    torusUnit k t * wordRootHom k w i (Multiplicative.ofAdd a) * (torusUnit k t)⁻¹ =
      wordRootHom k w i
        (Multiplicative.ofAdd ((t (wordAction w (basisRoot i).val)).toMul.val * a)) := by
  apply (MulAut.conj ((wordUnit k w)⁻¹)).injective
  have h := torus_rootHom_conjugation k
    (t.comp (wordAction w).toLinearMap.toAddMonoidHom) i a
  rw [← wordUnit_inv_torus_conjugation k w t] at h
  simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe,
    MulAut.conj_apply, wordRootHom_apply, mul_inv_rev, inv_inv,
    mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left,
    inv_mul_cancel, mul_inv_cancel, one_mul, mul_one] using h

variable {k} {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem matrixPoint_commute_wordRootHom_iff (w : List (Fin 8)) (i : Fin 8) (a : k) :
    Commute (matrixPoint hζ) (wordRootHom k w i (Multiplicative.ofAdd a)) ↔
      a = 0 ∨ rootResidue (wordAction w (basisRoot i).val) = 0 := by
  have hconj := torus_wordRootHom_conjugation k w (point hζ) i a
  change matrixPoint hζ * wordRootHom k w i (Multiplicative.ofAdd a) *
      (matrixPoint hζ)⁻¹ = _ at hconj
  constructor
  · intro hc
    by_cases ha : a = 0
    · exact Or.inl ha
    · have he := wordRootHom_injective k w i (hconj.symm.trans hc.mul_inv_cancel)
      have hv := congrArg Multiplicative.toAdd he
      exact Or.inr ((point_unit_eq_one_iff hζ _).mp
        (Units.ext ((mul_eq_right₀ ha).mp hv)))
  · intro h
    have hv : (point hζ (wordAction w (basisRoot i).val)).toMul.val * a = a := by
      rcases h with ha | hr
      · simp only [ha, mul_zero]
      · rw [(point_unit_eq_one_iff hζ _).mpr hr, Units.val_one, one_mul]
    rw [hv] at hconj
    exact (mul_inv_eq_iff_eq_mul).mp hconj

theorem matrixPoint_commute_wordRootHom_labels (w : List (Fin 8)) (i : Fin 8) (a : k) :
    Commute (matrixPoint hζ) (wordRootHom k w i (Multiplicative.ofAdd a)) ↔
      a = 0 ∨
        (∃ j l : Fin 5, j ≠ l ∧
          (wordAction w (basisRoot i).val).val = (root (Fin 5) j l, 0)) ∨
        (∃ j l : Fin 5, j ≠ l ∧
          (wordAction w (basisRoot i).val).val = (0, root (Fin 5) j l)) := by
  rw [matrixPoint_commute_wordRootHom_iff]
  apply or_congr Iff.rfl
  have hn : pairForm (wordAction w (basisRoot i).val).val
      (wordAction w (basisRoot i).val).val = 2 :=
    (wordAction_isometry w _ _).trans (basisRoot i).property
  exact ⟨fun hr => (kernel_norm_two_iff _).mp ⟨hr, hn⟩,
    fun h => ((kernel_norm_two_iff _).mpr h).1⟩

theorem wordRootHom_mem_pointCentralizer_iff (w : List (Fin 8)) (i : Fin 8) (a : k) :
    (⟨wordRootHom k w i (Multiplicative.ofAdd a), wordRootHom_mem k w i a⟩ :
      rootGenerated k) ∈ pointCentralizer hζ ↔
      a = 0 ∨ rootResidue (wordAction w (basisRoot i).val) = 0 :=
  (mem_pointCentralizer hζ _).trans (matrixPoint_commute_wordRootHom_iff hζ w i a)

end Feit.TypeA4PairWordRootCentralizerR22
