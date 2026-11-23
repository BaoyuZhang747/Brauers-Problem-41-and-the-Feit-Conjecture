import Feit.G2PrincipalHeckeEvaluationR26
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Twelve literal alternating words span the canonical equal-parameter G2
Hecke algebra. Only the presented quadratic and six-term braid relations are
used; no Coxeter basis, dimension, splitting or original flag identification
is supplied as an input. -/
noncomputable section
namespace Feit.G2PrincipalNormalFormR27
open Feit.G2PrincipalHeckeEvaluationR26

abbrev gen (q : ℚ) (i : Fin 2) : Hecke q :=
  CoxeterHeckePresentationR2.generator ℚ CoxeterMatrix.G₂ (fun _ => q) i

def normalValue (q : ℚ) : Fin 12 → Hecke q :=
  ![1, gen q 0, gen q 1, gen q 0 * gen q 1, gen q 1 * gen q 0,
    gen q 0 * (gen q 1 * gen q 0), gen q 1 * (gen q 0 * gen q 1),
    gen q 0 * (gen q 1 * (gen q 0 * gen q 1)),
    gen q 1 * (gen q 0 * (gen q 1 * gen q 0)),
    gen q 0 * (gen q 1 * (gen q 0 * (gen q 1 * gen q 0))),
    gen q 1 * (gen q 0 * (gen q 1 * (gen q 0 * gen q 1))),
    gen q 0 * (gen q 1 * (gen q 0 * (gen q 1 * (gen q 0 * gen q 1))))]

def normalSpan (q : ℚ) : Submodule ℚ (Hecke q) :=
  Submodule.span ℚ (Set.range (normalValue q))

theorem normalValue_mem (q : ℚ) (j : Fin 12) : normalValue q j ∈ normalSpan q :=
  Submodule.subset_span (Set.mem_range_self j)

theorem double_mul (q : ℚ) (i : Fin 2) (x : Hecke q) :
    gen q i * (gen q i * x) = (q - 1) • (gen q i * x) + q • x := by
  rw [← mul_assoc, CoxeterHeckePresentationR2.generator_sq, add_mul, mul_assoc]
  simp only [Algebra.smul_def, map_sub, map_one]

theorem normalValue_braid (q : ℚ) :
    normalValue q 11 = gen q 1 * normalValue q 9 := by
  have h := CoxeterHeckePresentationR2.braid ℚ CoxeterMatrix.G₂ (fun _ => q) 0 1
  change CoxeterHeckePresentationR2.word (gen q) [0, 1, 0, 1, 0, 1] =
    CoxeterHeckePresentationR2.word (gen q) [1, 0, 1, 0, 1, 0] at h
  simpa [CoxeterHeckePresentationR2.word, normalValue] using h

theorem generator_mul_normalValue_mem (q : ℚ) (i : Fin 2) (j : Fin 12) :
    gen q i * normalValue q j ∈ normalSpan q := by
  have hm := normalValue_mem q
  have hd (i : Fin 2) (a b : Fin 12)
      (he : normalValue q a = gen q i * normalValue q b) :
      gen q i * normalValue q a ∈ normalSpan q := by
    rw [he, double_mul, ← he]
    exact (normalSpan q).add_mem ((normalSpan q).smul_mem _ (hm a))
      ((normalSpan q).smul_mem _ (hm b))
  fin_cases i <;> fin_cases j
  · simpa [normalValue] using hm 1
  · exact hd 0 1 0 (by simp [normalValue])
  · exact hm 3
  · exact hd 0 3 2 rfl
  · exact hm 5
  · exact hd 0 5 4 rfl
  · exact hm 7
  · exact hd 0 7 6 rfl
  · exact hm 9
  · exact hd 0 9 8 rfl
  · exact hm 11
  · exact hd 0 11 10 rfl
  · simpa [normalValue] using hm 2
  · exact hm 4
  · exact hd 1 2 0 (by simp [normalValue])
  · exact hm 6
  · exact hd 1 4 1 rfl
  · exact hm 8
  · exact hd 1 6 3 rfl
  · exact hm 10
  · exact hd 1 8 5 rfl
  · change gen q 1 * normalValue q 9 ∈ normalSpan q
    rw [← normalValue_braid]
    exact hm 11
  · exact hd 1 10 7 rfl
  · exact hd 1 11 9 (normalValue_braid q)

theorem generator_mul_mem (q : ℚ) (i : Fin 2) (x : Hecke q)
    (hx : x ∈ normalSpan q) : gen q i * x ∈ normalSpan q := by
  change x ∈ Submodule.span ℚ (Set.range (normalValue q)) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact generator_mul_normalValue_mem q i j
  | zero => simpa only [mul_zero] using (normalSpan q).zero_mem
  | add x y hx hy ihx ihy =>
    simpa only [mul_add] using (normalSpan q).add_mem ihx ihy
  | smul c x hx ih =>
    simpa only [Algebra.mul_smul_comm] using (normalSpan q).smul_mem c ih

theorem span_normalValue (q : ℚ) : normalSpan q = ⊤ := by
  have hone : (1 : Hecke q) ∈ normalSpan q := normalValue_mem q 0
  have hmul (a : Hecke q) : ∀ y, y ∈ normalSpan q → a * y ∈ normalSpan q := by
    refine CoxeterHeckePresentationR2.generator_induction ℚ CoxeterMatrix.G₂ (fun _ => q)
      (P := fun a => ∀ y, y ∈ normalSpan q → a * y ∈ normalSpan q) ?_ ?_ ?_ ?_ a
    · intro c y hy
      simpa only [← Algebra.smul_def] using (normalSpan q).smul_mem c hy
    · intro i y hy
      exact generator_mul_mem q i y hy
    · intro a b ha hb y hy
      simpa only [add_mul] using (normalSpan q).add_mem (ha y hy) (hb y hy)
    · intro a b ha hb y hy
      simpa only [mul_assoc] using ha (b * y) (hb y hy)
  apply top_unique
  intro x _
  simpa only [mul_one] using hmul x 1 hone

theorem finiteDimensional (q : ℚ) : FiniteDimensional ℚ (Hecke q) := by
  haveI : FiniteDimensional ℚ (normalSpan q) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range (normalValue q))
  haveI : FiniteDimensional ℚ (⊤ : Submodule ℚ (Hecke q)) := by
    rw [← span_normalValue q]
    infer_instance
  exact Submodule.topEquiv.finiteDimensional

theorem finrank_le_twelve (q : ℚ) : Module.finrank ℚ (Hecke q) ≤ 12 := by
  simpa using _root_.finrank_le_of_span_eq_top (R := ℚ)
    (v := normalValue q) (span_normalValue q)

end Feit.G2PrincipalNormalFormR27
