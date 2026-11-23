import Feit.RootBaseSpanSignsR15

/-! Extremality is stated through finite nonnegative linear combinations.
The predicate contains no reflection or inversion condition. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.PositiveExtremeRayR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def ExtremePositiveRay (S : Set V) (q : V) : Prop :=
  q ∈ S ∧ ∀ (n : ℕ) (v : Fin n → V) (c : Fin n → ℚ),
    (∀ i, v i ∈ S) → (∀ i, 0 ≤ c i) → (∑ i, c i • v i) = q →
    ∀ i, 0 < c i → ∃ s : ℚ, 0 < s ∧ v i = s • q

theorem same_ray_of_positive_sum {S : Set V} {q r z : V}
    (hq : ExtremePositiveRay S q) (f : V →ₗ[ℚ] ℚ)
    (hf : ∀ x ∈ S, 0 < f x) (hr : r ∈ S) (hz : z ∈ S)
    (c : ℚ) (h : r + z = c • q) : ∃ s : ℚ, 0 < s ∧ r = s • q := by
  have hqpos := hf q hq.1
  have hrpos := hf r hr
  have hzpos := hf z hz
  have he := congrArg f h
  simp only [map_add, map_smul, smul_eq_mul] at he
  have hc : 0 < c := by nlinarith
  have hsum : (∑ i : Fin 2, c⁻¹ • (![r, z] : Fin 2 → V) i) = q := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [← smul_add, h, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hm : ∀ i : Fin 2, (![r, z] : Fin 2 → V) i ∈ S := by
    intro i
    fin_cases i
    · simpa using hr
    · simpa using hz
  have hp : 0 < c⁻¹ := inv_pos.mpr hc
  simpa using hq.2 2 ![r, z] (fun _ => c⁻¹) hm (fun _ => hp.le) hsum 0 hp

end Feit.PositiveExtremeRayR17
