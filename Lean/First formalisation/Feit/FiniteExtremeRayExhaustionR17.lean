import Feit.FinitePositiveConeGeneratorsR17
import Mathlib.Data.Fintype.EquivFin

/-! Extreme rays of a positive set are exhausted by any finite nonnegative
generating set. The finite combination and positivity are explicit; no
root-system, basis, or exhaustion premise is assumed. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.FiniteExtremeRayExhaustionR17
open PositiveExtremeRayR17 FinitePositiveConeGeneratorsR17

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem exists_generator_positive_ray {S : Set V} {T : Finset V} {x : V}
    (hTS : ∀ q ∈ T, q ∈ S) (hx : ExtremePositiveRay S x)
    (hcomb : NonnegativeCombination T x) (f : V →ₗ[ℚ] ℚ)
    (hf : ∀ q ∈ S, 0 < f q) :
    ∃ q ∈ T, ∃ s : ℚ, 0 < s ∧ x = s • q := by
  obtain ⟨c, hc, hsum⟩ := hcomb
  let e : Fin (Fintype.card ↥T) ≃ ↥T := (Fintype.equivFin ↥T).symm
  have hsum' : (∑ i, c (e i) • (e i : V)) = x := by
    calc
      (∑ i, c (e i) • (e i : V)) = ∑ q : ↥T, c q • (q : V) :=
        e.sum_comp (fun q : ↥T => c q • (q : V))
      _ = ∑ q ∈ T, c q • q := Finset.sum_coe_sort T (fun q => c q • q)
      _ = x := hsum
  have hpos : ∃ i, 0 < c (e i) := by
    by_contra hn
    have hz : ∀ i, c (e i) = 0 := by
      intro i
      exact le_antisymm (le_of_not_gt (fun hi => hn ⟨i, hi⟩))
        (hc (e i) (e i).property)
    have hxzero : x = 0 := by
      rw [← hsum']
      simp only [hz, zero_smul, Finset.sum_const_zero]
    have hp := hf x hx.1
    rw [hxzero, map_zero] at hp
    exact (lt_irrefl 0) hp
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨s, hs, he⟩ := hx.2 (Fintype.card ↥T) (fun i => (e i : V))
    (fun i => c (e i)) (fun i => hTS (e i) (e i).property)
    (fun i => hc (e i) (e i).property) hsum' i hi
  refine ⟨e i, (e i).property, s⁻¹, inv_pos.mpr hs, ?_⟩
  rw [he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem extreme_of_pos_smul {S : Set V} {q x : V}
    (hq : ExtremePositiveRay S q) (hx : x ∈ S) {s : ℚ}
    (hs : 0 < s) (he : x = s • q) : ExtremePositiveRay S x := by
  refine ⟨hx, ?_⟩
  intro n v c hv hc hsum i hi
  have hsum' : (∑ j, (s⁻¹ * c j) • v j) = q := by
    calc
      (∑ j, (s⁻¹ * c j) • v j) = s⁻¹ • (∑ j, c j • v j) := by
        simp only [mul_smul, Finset.smul_sum]
      _ = q := by rw [hsum, he, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  obtain ⟨u, hu, hvi⟩ := hq.2 n v (fun j => s⁻¹ * c j) hv
    (fun j => mul_nonneg (inv_pos.mpr hs).le (hc j)) hsum' i
    (mul_pos (inv_pos.mpr hs) hi)
  refine ⟨u * s⁻¹, mul_pos hu (inv_pos.mpr hs), ?_⟩
  rw [he, smul_smul, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]
  exact hvi

theorem extreme_iff_generator_positive_ray {S : Set V} {T : Finset V} {x : V}
    (hTS : ∀ q ∈ T, q ∈ S) (hT : ∀ q ∈ T, ExtremePositiveRay S q)
    (hx : x ∈ S) (hcomb : NonnegativeCombination T x)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ q ∈ S, 0 < f q) :
    ExtremePositiveRay S x ↔ ∃ q ∈ T, ∃ s : ℚ, 0 < s ∧ x = s • q := by
  constructor
  · intro he
    exact exists_generator_positive_ray hTS he hcomb f hf
  · rintro ⟨q, hq, s, hs, he⟩
    exact extreme_of_pos_smul (hT q hq) hx hs he

end Feit.FiniteExtremeRayExhaustionR17
