import Feit.G2PrincipalNormalFormR27
import Feit.G2PrincipalCentralSeparationR27
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The SAME six actual evaluations split the canonical G2 Hecke algebra.
Surjectivity is derived by explicit central separation and the existing matrix
images; the twelve-word span then proves injectivity. No dimension, splitting,
semisimplicity or classification is supplied as a premise. -/
noncomputable section
namespace Feit.G2PrincipalSplitR27
open Feit.G2PrincipalHeckeEvaluationR26 Feit.G2PrincipalHeckeSwapR26
open Feit.G2PrincipalScalarCharactersR26 Feit.G2PrincipalHeckeMatricesR26
open Feit.G2PrincipalCentralSeparationR27
open scoped BigOperators

abbrev SplitTarget := ((Bool × Bool) → ℚ) × (Mat × Mat)

def plusEvaluation (q : ℚ) (hq : 1 < q) : Hecke q →ₐ[ℚ] Mat :=
  evaluation q 1 (by linarith) (Or.inl rfl)

def minusEvaluation (q : ℚ) (hq : 1 < q) : Hecke q →ₐ[ℚ] Mat :=
  evaluation q (-1) (by linarith) (Or.inr rfl)

def combinedEvaluation (q : ℚ) (hq : 1 < q) : Hecke q →ₐ[ℚ] SplitTarget :=
  (AlgHom.pi (fun p : Bool × Bool => character q p.1 p.2)).prod
    ((plusEvaluation q hq).prod (minusEvaluation q hq))

theorem combinedEvaluation_apply (q : ℚ) (hq : 1 < q) (x : Hecke q) :
    combinedEvaluation q hq x =
      ((fun p => character q p.1 p.2 x), plusEvaluation q hq x, minusEvaluation q hq x) := rfl

theorem character_projector (q : ℚ) (hq : 1 < q) (i : Fin 4) (a b : Bool) :
    character q a b (classProjector q i) = if i = (if a = b then 0 else 1) then 1 else 0 := by
  apply classProjector_values q hq i (if a = b then 0 else 1) (character q a b)
  simpa using character_centralElement q a b

theorem plus_projector (q : ℚ) (hq : 1 < q) (i : Fin 4) :
    plusEvaluation q hq (classProjector q i) = if i = 2 then 1 else 0 := by
  apply classProjector_values q hq i 2 (plusEvaluation q hq)
  simpa [plusEvaluation, classValue] using
    evaluation_centralElement q 1 (by linarith) (Or.inl rfl)

theorem minus_projector (q : ℚ) (hq : 1 < q) (i : Fin 4) :
    minusEvaluation q hq (classProjector q i) = if i = 3 then 1 else 0 := by
  apply classProjector_values q hq i 3 (minusEvaluation q hq)
  simpa [minusEvaluation, classValue] using
    evaluation_centralElement q (-1) (by linarith) (Or.inr rfl)

def scalarSelector (q : ℚ) : Bool → Hecke q
  | false => (q + 1)⁻¹ • (q • (1 : Hecke q) - gen q 0)
  | true => (q + 1)⁻¹ • (gen q 0 + 1)

def scalarLift (q : ℚ) (a b : Bool) : Hecke q :=
  classProjector q (if a = b then 0 else 1) * scalarSelector q a

theorem character_scalarLift (q : ℚ) (hq : 1 < q) (a b c d : Bool) :
    character q c d (scalarLift q a b) = if (a, b) = (c, d) then 1 else 0 := by
  have hd : q + 1 ≠ 0 := by linarith
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [scalarLift, map_mul, character_projector q hq, scalarSelector,
      map_smul, map_sub, map_add, map_one, character_zero, signValue, smul_eq_mul] <;>
    field_simp [hd] <;> ring

theorem plus_scalarLift (q : ℚ) (hq : 1 < q) (a b : Bool) :
    plusEvaluation q hq (scalarLift q a b) = 0 := by
  rw [scalarLift, map_mul, plus_projector]
  cases a <;> cases b <;> norm_num [Fin.ext_iff]

theorem minus_scalarLift (q : ℚ) (hq : 1 < q) (a b : Bool) :
    minusEvaluation q hq (scalarLift q a b) = 0 := by
  rw [scalarLift, map_mul, minus_projector]
  cases a <;> cases b <;> norm_num [Fin.ext_iff]

theorem character_matrixLift (q : ℚ) (hq : 1 < q) (x : Hecke q) (a b : Bool) :
    character q a b (classProjector q 2 * x) = 0 ∧
      character q a b (classProjector q 3 * x) = 0 := by
  simp only [map_mul, character_projector q hq]
  cases a <;> cases b <;> norm_num [Fin.ext_iff]

theorem plus_matrixLift (q : ℚ) (hq : 1 < q) (x y : Hecke q) :
    plusEvaluation q hq (classProjector q 2 * x + classProjector q 3 * y) =
      plusEvaluation q hq x := by
  simp only [map_add, map_mul, plus_projector q hq]
  norm_num [Fin.ext_iff]

theorem minus_matrixLift (q : ℚ) (hq : 1 < q) (x y : Hecke q) :
    minusEvaluation q hq (classProjector q 2 * x + classProjector q 3 * y) =
      minusEvaluation q hq y := by
  simp only [map_add, map_mul, minus_projector q hq]
  norm_num [Fin.ext_iff]

theorem combinedEvaluation_surjective (q : ℚ) (hq : 1 < q) :
    Function.Surjective (combinedEvaluation q hq) := by
  rintro ⟨f, M, N⟩
  obtain ⟨x, hx⟩ := evaluation_surjective q 1 hq (Or.inl rfl) M
  obtain ⟨y, hy⟩ := evaluation_surjective q (-1) hq (Or.inr rfl) N
  refine ⟨(∑ p : Bool × Bool, f p • scalarLift q p.1 p.2) +
    (classProjector q 2 * x + classProjector q 3 * y), ?_⟩
  apply Prod.ext
  · funext p
    change character q p.1 p.2 _ = f p
    simp only [map_add, map_sum, map_smul, character_scalarLift q hq,
      (character_matrixLift q hq x p.1 p.2).1,
      (character_matrixLift q hq y p.1 p.2).2, add_zero]
    simp
  · apply Prod.ext
    · change plusEvaluation q hq _ = M
      rw [map_add, plus_matrixLift]
      simp only [map_sum, map_smul, plus_scalarLift q hq,
        smul_zero, Finset.sum_const_zero, zero_add]
      exact hx
    · change minusEvaluation q hq _ = N
      rw [map_add, minus_matrixLift]
      simp only [map_sum, map_smul, minus_scalarLift q hq,
        smul_zero, Finset.sum_const_zero, zero_add]
      exact hy

theorem target_finrank : Module.finrank ℚ SplitTarget = 12 := by
  norm_num [SplitTarget, Mat, Module.finrank_prod, Module.finrank_matrix,
    Module.finrank_pi, Module.finrank_self]

theorem finrank_eq_twelve (q : ℚ) (hq : 1 < q) :
    Module.finrank ℚ (Hecke q) = 12 := by
  letI := G2PrincipalNormalFormR27.finiteDimensional q
  have hlow := LinearMap.finrank_le_finrank_of_surjective
    (f := (combinedEvaluation q hq).toLinearMap) (combinedEvaluation_surjective q hq)
  rw [target_finrank] at hlow
  exact le_antisymm (G2PrincipalNormalFormR27.finrank_le_twelve q) hlow

theorem combinedEvaluation_bijective (q : ℚ) (hq : 1 < q) :
    Function.Bijective (combinedEvaluation q hq) := by
  letI := G2PrincipalNormalFormR27.finiteDimensional q
  have hdim : Module.finrank ℚ (Hecke q) = Module.finrank ℚ SplitTarget := by
    rw [finrank_eq_twelve q hq, target_finrank]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (combinedEvaluation q hq).toLinearMap)).mpr
      (combinedEvaluation_surjective q hq), combinedEvaluation_surjective q hq⟩

def splitEquiv (q : ℚ) (hq : 1 < q) : Hecke q ≃ₐ[ℚ] SplitTarget :=
  AlgEquiv.ofBijective (combinedEvaluation q hq) (combinedEvaluation_bijective q hq)

theorem splitEquiv_apply (q : ℚ) (hq : 1 < q) (x : Hecke q) :
    splitEquiv q hq x =
      ((fun p => character q p.1 p.2 x), plusEvaluation q hq x, minusEvaluation q hq x) := rfl

end Feit.G2PrincipalSplitR27
